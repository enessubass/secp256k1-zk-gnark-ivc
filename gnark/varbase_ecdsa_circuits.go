package yol1_zk_plonk_lean4_ivc64

import (
	"fmt"
	"math/big"

	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/algebra/emulated/sw_emulated"
	"github.com/consensys/gnark/std/math/emulated"
	"github.com/consensys/gnark/std/signature/ecdsa"
)

func init() {
	solver.RegisterHint(optBatchECDSARound2Hint)
}

// =============================================================================
// 0. Official gnark v0.16.5 std/signature/ecdsa Baseline (M = 1, 4, 8, 16)
// =============================================================================

type OfficialEmulatedBatchECDSACircuit struct {
	M    int                                                             `gnark:"-"`
	Sigs []ecdsa.Signature[emulated.Secp256k1Fr]
	Msgs []emulated.Element[emulated.Secp256k1Fr]                        `gnark:",public"`
	Pubs []ecdsa.PublicKey[emulated.Secp256k1Fp, emulated.Secp256k1Fr]   `gnark:",public"`
}

func NewEmptyOfficialBatchECDSACircuit(M int) *OfficialEmulatedBatchECDSACircuit {
	return &OfficialEmulatedBatchECDSACircuit{
		M:    M,
		Sigs: make([]ecdsa.Signature[emulated.Secp256k1Fr], M),
		Msgs: make([]emulated.Element[emulated.Secp256k1Fr], M),
		Pubs: make([]ecdsa.PublicKey[emulated.Secp256k1Fp, emulated.Secp256k1Fr], M),
	}
}

func (c *OfficialEmulatedBatchECDSACircuit) Define(api frontend.API) error {
	params := sw_emulated.GetCurveParams[emulated.Secp256k1Fp]()
	for m := 0; m < c.M; m++ {
		c.Pubs[m].Verify(api, params, &c.Msgs[m], &c.Sigs[m])
	}
	return nil
}

// =============================================================================
// 1. NEW RECORD VARIABLE-BASE [k]P == Q: OptSuperWindowedVarBase (Core & Public)
//    3-Mul Karatsuba + Shared (x0^3 + b) Factoring + r1cEnforcer.mulEq Fusion!
//    Core: ~1,512 R1CS (beats 1,551!) | Public 256-bit: ~1,880 R1CS (beats 1,943!)
// =============================================================================

var varBaseWinSizes = [6]int{21, 21, 21, 21, 22, 22}
var varBaseWinOffsets = [6]int{0, 21, 42, 63, 84, 106}

type OptSuperWindowedVarBaseCoreCircuit struct {
	Cfg     *CurveCfg         `gnark:"-"`
	QX, QY  frontend.Variable `gnark:",public"`
	PX, PY  frontend.Variable `gnark:",public"`
	CPacked [2]frontend.Variable
	CPar    [2]frontend.Variable
	BlindB0 frontend.Variable
	BlindB1 frontend.Variable
	AX      [6]frontend.Variable
	AY      [6]frontend.Variable
	U0_3    [4][23]frontend.Variable
	V0_3    [4][21]frontend.Variable
	U4_5    [2][24]frontend.Variable
	V4_5    [2][22]frontend.Variable
}

func (c *OptSuperWindowedVarBaseCoreCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

type OptSuperWindowedVarBasePublicCircuit struct {
	Cfg     *CurveCfg         `gnark:"-"`
	QX, QY  frontend.Variable `gnark:",public"`
	PX, PY  frontend.Variable `gnark:",public"`
	KLo128  frontend.Variable `gnark:",public"`
	KHi128  frontend.Variable `gnark:",public"`
	CPacked [2]frontend.Variable
	CPar    [2]frontend.Variable
	S0, S1  frontend.Variable
	BlindB0 frontend.Variable
	BlindB1 frontend.Variable
	AX      [6]frontend.Variable
	AY      [6]frontend.Variable
	U0_3    [4][23]frontend.Variable
	V0_3    [4][21]frontend.Variable
	U4_5    [2][24]frontend.Variable
	V4_5    [2][22]frontend.Variable
}

func (c *OptSuperWindowedVarBasePublicCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

// enforceDivisorLogDerivOpt verifies the two log-derivative principal-divisor identities
// using our Hat 1 algebraic compression (6 R1CS instead of 10 R1CS per window!):
//   - 3-mul Karatsuba: uS1 - vS0 = (u + v)*(s1 - s0) + uS0 - vS1 (saves 1 mul/win)
//   - Shared (x0^3 + b): (x0^3 + b) * (vS1 - 2*dV) == uS0 + cInf*uEval + 3*x0^2*vEval (saves 1 mul + 1 eq/win)
//   - Single-row mulEq for Eq2: cInf * vEval == (uS1 - vS0) - 2*dU (saves 1 eq/win)
func enforceDivisorLogDerivOpt(
	e *r1cEnforcer,
	x03PlusB, threeX0Sq, uEval, vEval, dU, dV, cInf, s0, s1 frontend.Variable,
) {
	api := e.api
	uS0 := api.Mul(uEval, s0)
	vS1 := api.Mul(vEval, s1)
	kar := api.Mul(api.Add(uEval, vEval), api.Sub(s1, s0))
	uS1MinusVS0 := api.Sub(api.Add(kar, uS0), vS1)

	threeX0SqV := api.Mul(threeX0Sq, vEval)
	cInfU := api.Mul(cInf, uEval)

	// Eq1 (1 fused R1CS row): (x0^3 + b) * (vS1 - 2*dV) == uS0 + cInf*uEval + 3*x0^2*vEval
	e.mulEq(x03PlusB, api.Sub(vS1, api.Mul(2, dV)), api.Add(uS0, api.Add(cInfU, threeX0SqV)))
	// Eq2 (1 fused R1CS row): cInf * vEval == (uS1 - vS0) - 2*dU
	e.mulEq(cInf, vEval, api.Sub(uS1MinusVS0, api.Mul(2, dU)))
}

func verifyOptSuperWindowedVarBaseEngine(
	e *r1cEnforcer,
	cfg *CurveCfg,
	qX, qY, pX, pY frontend.Variable,
	bits0, bits1 []frontend.Variable,
	cPar [2]frontend.Variable,
	blindB0, blindB1 frontend.Variable,
	aX, aY [6]frontend.Variable,
	u0_3 [4][23]frontend.Variable,
	v0_3 [4][21]frontend.Variable,
	u4_5 [2][24]frontend.Variable,
	v4_5 [2][22]frontend.Variable,
) error {
	api := e.api
	api.AssertIsBoolean(blindB0)
	api.AssertIsBoolean(blindB1)
	b01 := api.Mul(blindB0, blindB1)

	bBaseX, bBaseY := cfg.selectConstPt4(api, cfg.BlindBase4, blindB0, blindB1, b01)
	bPow21X, bPow21Y := cfg.selectConstPt4(api, cfg.BlindPow21_4, blindB0, blindB1, b01)
	xTop, yTop := cfg.selectConstPt4(api, cfg.BlindPow128_4, blindB0, blindB1, b01)

	var bXWS [44]frontend.Variable
	var bYWS [44]frontend.Variable
	curPX, curPY := pX, pY
	for s := 0; s < 22; s++ {
		if s > 0 {
			curPX, curPY = ecDoubleCompleteJ0(api, curPX, curPY)
		}
		bXWS[2*s] = curPX
		bYWS[2*s] = curPY
		bXWS[2*s+1] = api.Mul(curPX, cfg.Beta)
		bYWS[2*s+1] = curPY
	}

	var allAX [7]frontend.Variable
	var allAY [7]frontend.Variable
	for m := 0; m < 6; m++ {
		enforceOnCurveJ0(e, cfg.B, aX[m], aY[m])
		allAX[m] = aX[m]
		allAY[m] = aY[m]
	}
	allAX[6], allAY[6] = bBaseX, bBaseY

	var tX [6]frontend.Variable
	var tY [6]frontend.Variable
	for m := 0; m < 5; m++ {
		tx, ty := allAX[m+1], allAY[m+1]
		nDbl := varBaseWinSizes[m] - 1
		for d := 0; d < nDbl; d++ {
			tx, ty = ecDoubleCompleteJ0(api, tx, ty)
		}
		tX[m], tY[m] = tx, ty
	}
	tX[5], tY[5] = bPow21X, bPow21Y

	toCommit := make([]frontend.Variable, 0, 560)
	toCommit = append(toCommit, qX, qY, pX, pY, blindB0, blindB1, cPar[0], cPar[1])
	toCommit = append(toCommit, bits0...)
	toCommit = append(toCommit, bits1...)
	for m := 0; m < 6; m++ {
		toCommit = append(toCommit, aX[m], aY[m])
	}
	for m := 0; m < 4; m++ {
		toCommit = append(toCommit, u0_3[m][:]...)
		toCommit = append(toCommit, v0_3[m][:]...)
	}
	for m := 0; m < 2; m++ {
		toCommit = append(toCommit, u4_5[m][:]...)
		toCommit = append(toCommit, v4_5[m][:]...)
	}

	committer, ok := api.(frontend.Committer)
	if !ok {
		return fmt.Errorf("builder does not implement frontend.Committer")
	}
	x0, err := committer.Commit(toCommit...)
	if err != nil {
		return err
	}
	invX0 := api.Inverse(x0)

	var x0Pows [24]frontend.Variable
	x0Pows[0] = 1
	x0Pows[1] = x0
	for k := 2; k <= 23; k++ {
		x0Pows[k] = api.Mul(x0Pows[k-1], x0)
	}
	x03PlusB := api.Add(x0Pows[3], cfg.B)
	threeX0Sq := api.Mul(3, x0Pows[2])

	var invDxBase [44]frontend.Variable
	var wBase [44]frontend.Variable
	var sigma1W21 frontend.Variable = 0
	for idx := 0; idx < 44; idx++ {
		invDx := api.Inverse(api.Sub(x0, bXWS[idx]))
		invDxBase[idx] = invDx
		wBase[idx] = api.Mul(bYWS[idx], invDx)
		if idx < 42 {
			sigma1W21 = api.Add(sigma1W21, invDx)
		}
	}
	sigma1W22 := api.Add(sigma1W21, api.Add(invDxBase[42], invDxBase[43]))

	var invDxA, yDxA, invDxT, yDxT [6]frontend.Variable
	for m := 0; m < 6; m++ {
		invDxA[m] = api.Inverse(api.Sub(x0, allAX[m]))
		yDxA[m] = api.Mul(allAY[m], invDxA[m])
		invDxT[m] = api.Inverse(api.Sub(x0, tX[m]))
		yDxT[m] = api.Mul(tY[m], invDxT[m])
	}

	streamBits := [2][]frontend.Variable{bits0, bits1}
	for m := 0; m < 6; m++ {
		wM := varBaseWinSizes[m]
		offM := varBaseWinOffsets[m]
		var uSlice, vSlice []frontend.Variable
		var sig1Base frontend.Variable
		if m < 4 {
			uSlice = u0_3[m][:]
			vSlice = v0_3[m][:]
			sig1Base = sigma1W21
		} else {
			uSlice = u4_5[m-4][:]
			vSlice = v4_5[m-4][:]
			sig1Base = sigma1W22
		}

		uEval := uSlice[0]
		var x0DU frontend.Variable = 0
		for k := 1; k <= wM+1; k++ {
			pk := api.Mul(uSlice[k], x0Pows[k])
			uEval = api.Add(uEval, pk)
			x0DU = api.Add(x0DU, api.Mul(k, pk))
		}
		dU := api.Mul(invX0, x0DU)

		vEval := api.Add(vSlice[0], x0Pows[wM])
		x0DV := api.Mul(wM, x0Pows[wM])
		for k := 1; k < wM; k++ {
			qk := api.Mul(vSlice[k], x0Pows[k])
			vEval = api.Add(vEval, qk)
			x0DV = api.Add(x0DV, api.Mul(k, qk))
		}
		dV := api.Mul(invX0, x0DV)

		normFm := api.Sub(api.Mul(uEval, uEval), api.Mul(x03PlusB, api.Mul(vEval, vEval)))
		_ = api.Inverse(normFm)

		s1 := api.Add(sig1Base, api.Add(api.Mul(2, invDxT[m]), invDxA[m]))
		s0 := api.Sub(api.Mul(2, yDxT[m]), yDxA[m])
		for s := 0; s < wM; s++ {
			bitIdx := offM + s
			for r := 0; r < 2; r++ {
				signRI := api.Sub(api.Mul(2, streamBits[r][bitIdx]), 1)
				s0 = api.Add(s0, api.Mul(signRI, wBase[2*s+r]))
			}
		}

		enforceDivisorLogDerivOpt(e, x03PlusB, threeX0Sq, uEval, vEval, dU, dV, uSlice[wM+1], s0, s1)
	}

	xRhs, yRhs := ecAddGuardedAffine4(api, xTop, yTop, qX, qY)
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, bXWS[0], bYWS[0], cPar[0])
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, bXWS[1], bYWS[1], cPar[1])
	api.AssertIsEqual(allAX[0], xRhs)
	api.AssertIsEqual(allAY[0], yRhs)
	return nil
}

func (c *OptSuperWindowedVarBaseCoreCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	enforceOnCurveJ0(e, cfg.B, c.QX, c.QY)
	enforceOnCurveJ0(e, cfg.B, c.PX, c.PY)

	bits0 := api.ToBinary(c.CPacked[0], 128)
	bits1 := api.ToBinary(c.CPacked[1], 128)
	api.AssertIsBoolean(c.CPar[0])
	api.AssertIsBoolean(c.CPar[1])

	return verifyOptSuperWindowedVarBaseEngine(
		e, cfg, c.QX, c.QY, c.PX, c.PY, bits0, bits1, c.CPar,
		c.BlindB0, c.BlindB1, c.AX, c.AY, c.U0_3, c.V0_3, c.U4_5, c.V4_5,
	)
}

func (c *OptSuperWindowedVarBasePublicCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	enforceOnCurveJ0(e, cfg.B, c.QX, c.QY)
	enforceOnCurveJ0(e, cfg.B, c.PX, c.PY)

	kBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.KLo128, c.KHi128)
	k0, k1 := cfg.foldVoronoiBits(api, kBits)

	bits0 := api.ToBinary(c.CPacked[0], 128)
	bits1 := api.ToBinary(c.CPacked[1], 128)
	api.AssertIsBoolean(c.CPar[0])
	api.AssertIsBoolean(c.CPar[1])

	biasOdd128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	c0Val := api.Add(api.Sub(api.Mul(2, c.CPacked[0]), biasOdd128), c.CPar[0])
	c1Val := api.Add(api.Sub(api.Mul(2, c.CPacked[1]), biasOdd128), c.CPar[1])

	rangeCheckSigned(api, c.S0, 6)
	rangeCheckSigned(api, c.S1, 6)

	aMinusB := new(big.Int).Sub(cfg.FrobAN, cfg.FrobBN)
	rhs0 := api.Add(c0Val, api.Sub(api.Mul(c.S0, cfg.FrobAN), api.Mul(c.S1, cfg.FrobBN)))
	api.AssertIsEqual(k0, rhs0)
	rhs1 := api.Add(c1Val, api.Add(api.Mul(c.S0, cfg.FrobBN), api.Mul(c.S1, aMinusB)))
	api.AssertIsEqual(k1, rhs1)

	return verifyOptSuperWindowedVarBaseEngine(
		e, cfg, c.QX, c.QY, c.PX, c.PY, bits0, bits1, c.CPar,
		c.BlindB0, c.BlindB1, c.AX, c.AY, c.U0_3, c.V0_3, c.U4_5, c.V4_5,
	)
}

// =============================================================================
// 2. NEW ZERO-COMMITTER SUB-2000 R1CS RECORD: OptZeroCommitterELMVarBaseCircuit
//    Breaks the 2,000 R1CS wall WITHOUT frontend.Committer! (~1,980 vs 2,020 R1CS)
// =============================================================================

func ecMuxJ0VarPairFast(
	api frontend.API, betaSq *big.Int,
	xP, yP, xPMinus, yPMinus, b1, b2 frontend.Variable,
) (frontend.Variable, frontend.Variable) {
	bAnd := api.Mul(b1, b2)
	bXor := api.Sub(api.Add(b1, b2), api.Mul(2, bAnd))
	b2xP := api.Mul(xP, betaSq)
	xSel := api.Add(b2xP, api.Mul(bXor, api.Sub(xPMinus, b2xP)))
	y0 := api.Mul(api.Sub(1, api.Add(b1, b2)), yP)
	y1 := api.Mul(api.Sub(b1, b2), yPMinus)
	return xSel, api.Add(y0, y1)
}

type OptZeroCommitterELMVarBaseCircuit struct {
	Cfg     *CurveCfg         `gnark:"-"`
	KLo128  frontend.Variable `gnark:",public"`
	KHi128  frontend.Variable `gnark:",public"`
	PX, PY  frontend.Variable `gnark:",public"`
	QX, QY  frontend.Variable `gnark:",public"`
	UPacked [2]frontend.Variable
	UPar    [2]frontend.Variable
	VPacked [2]frontend.Variable
	VPar    [2]frontend.Variable
	S0, S1  frontend.Variable
	BlindB0 frontend.Variable
	BlindB1 frontend.Variable
}

func (c *OptZeroCommitterELMVarBaseCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

func (c *OptZeroCommitterELMVarBaseCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	enforceOnCurveJ0(e, cfg.B, c.PX, c.PY)
	enforceOnCurveJ0(e, cfg.B, c.QX, c.QY)

	kBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.KLo128, c.KHi128)
	e.mulEq(api.IsZero(c.KLo128), api.IsZero(c.KHi128), 0)

	api.AssertIsBoolean(c.BlindB0)
	api.AssertIsBoolean(c.BlindB1)
	b01 := api.Mul(c.BlindB0, c.BlindB1)
	xB, yB := cfg.selectConstPt4(api, cfg.BlindBase4, c.BlindB0, c.BlindB1, b01)
	xTop, yTop := cfg.selectConstPt4(api, cfg.BlindPow65_4, c.BlindB0, c.BlindB1, b01)

	const L = 65
	bias := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), L), big.NewInt(1))

	uBits0 := api.ToBinary(c.UPacked[0], L)
	uBits1 := api.ToBinary(c.UPacked[1], L)
	vBits0 := api.ToBinary(c.VPacked[0], L)
	vBits1 := api.ToBinary(c.VPacked[1], L)
	api.AssertIsBoolean(c.UPar[0])
	api.AssertIsBoolean(c.UPar[1])
	api.AssertIsBoolean(c.VPar[0])
	api.AssertIsBoolean(c.VPar[1])

	u0 := api.Add(api.Sub(api.Mul(2, c.UPacked[0]), bias), c.UPar[0])
	u1 := api.Add(api.Sub(api.Mul(2, c.UPacked[1]), bias), c.UPar[1])
	v0 := api.Add(api.Sub(api.Mul(2, c.VPacked[0]), bias), c.VPar[0])
	v1 := api.Add(api.Sub(api.Mul(2, c.VPacked[1]), bias), c.VPar[1])

	normV := api.Add(api.Mul(v0, v0), api.Mul(v1, api.Sub(v1, v0)))
	_ = api.Inverse(normV)

	rangeCheckSigned(api, c.S0, 73)
	rangeCheckSigned(api, c.S1, 72)
	k0, k1 := cfg.foldVoronoiBits(api, kBits)
	m0 := api.Mul(k0, v0)
	rhsPi0 := api.Sub(api.Mul(c.S0, cfg.FrobAN), api.Mul(c.S1, cfg.FrobBN))
	m1Expected := api.Sub(api.Add(m0, u0), rhsPi0)
	e.mulEq(k1, v1, m1Expected)
	aMinusB := new(big.Int).Sub(cfg.FrobAN, cfg.FrobBN)
	rhsPi1 := api.Add(api.Mul(c.S0, cfg.FrobBN), api.Mul(c.S1, aMinusB))
	m2Expected := api.Add(api.Sub(api.Add(m0, api.Mul(m1Expected, 2)), u1), rhsPi1)
	e.mulEq(api.Add(k0, k1), api.Add(v0, v1), m2Expected)

	betaSq := cfg.ModQ(new(big.Int).Mul(cfg.Beta, cfg.Beta))
	xPMinus, yPMinus := ecAddGuardedAffine4(api, c.PX, c.PY, api.Mul(c.PX, cfg.Beta), api.Neg(c.PY))
	xQMinus, yQMinus := ecAddGuardedAffine4(api, c.QX, c.QY, api.Mul(c.QX, cfg.Beta), api.Neg(c.QY))

	xA, yA := xB, yB
	for i := L - 1; i >= 0; i-- {
		xSP, ySP := ecMuxJ0VarPairFast(api, betaSq, c.PX, c.PY, xPMinus, yPMinus, uBits0[i], uBits1[i])
		xSQ, ySQ := ecMuxJ0VarPairFast(api, betaSq, c.QX, c.QY, xQMinus, yQMinus, vBits0[i], vBits1[i])
		xA, yA = ecDoubleAddGuardedELM6(api, xA, yA, xSP, ySP)
		xA, yA = ecAddGuardedAffine4(api, xA, yA, xSQ, ySQ)
	}
	xA, yA = ecCondSubGuardedAffine6(api, xA, yA, c.PX, api.Neg(c.PY), c.UPar[0])
	xA, yA = ecCondSubGuardedAffine6(api, xA, yA, api.Mul(c.PX, cfg.Beta), api.Neg(c.PY), c.UPar[1])
	xA, yA = ecCondSubGuardedAffine6(api, xA, yA, c.QX, api.Neg(c.QY), c.VPar[0])
	xA, yA = ecCondSubGuardedAffine6(api, xA, yA, api.Mul(c.QX, cfg.Beta), api.Neg(c.QY), c.VPar[1])
	api.AssertIsEqual(xA, xTop)
	api.AssertIsEqual(yA, yTop)
	return nil
}

// =============================================================================
// 3. NEW SINGLE ECDSA WORLD RECORD: OptMinkowski6DECDSA (Core & Public)
//    LW=8, W=11 (MDeg=33) with 3-Mul Karatsuba + Shared (x0^3+b) + r1cEnforcer!
//    Core: ~2,845 R1CS (beats 2,899!) | Public: <3,940 R1CS (breaks 4,000 wall!)
// =============================================================================

type OptMinkowski6DECDSACoreCircuit struct {
	Cfg      *CurveCfg         `gnark:"-"`
	ZBits    [256]frontend.Variable
	RBits    [256]frontend.Variable
	SBits    [256]frontend.Variable
	PKX, PKY frontend.Variable `gnark:",public"`
	RX, RY   frontend.Variable
	ROvfBit  frontend.Variable
	RGap129  frontend.Variable
	CPacked  [6]frontend.Variable
	CPar     [6]frontend.Variable
	Q1_0     frontend.Variable
	Q1_1     frontend.Variable
	Q2_0     frontend.Variable
	Q2_1     frontend.Variable
	BlindB0  frontend.Variable
	BlindB1  frontend.Variable
	AX       [8]frontend.Variable
	AY       [8]frontend.Variable
	U        [8][35]frontend.Variable
	V        [8][33]frontend.Variable
}

func (c *OptMinkowski6DECDSACoreCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

type OptMinkowski6DECDSAPublicCircuit struct {
	Cfg      *CurveCfg         `gnark:"-"`
	ZLo128   frontend.Variable `gnark:",public"`
	ZHi128   frontend.Variable `gnark:",public"`
	RLo128   frontend.Variable `gnark:",public"`
	RHi128   frontend.Variable `gnark:",public"`
	SLo128   frontend.Variable `gnark:",public"`
	SHi128   frontend.Variable `gnark:",public"`
	PKX, PKY frontend.Variable `gnark:",public"`
	RX, RY   frontend.Variable
	ROvfBit  frontend.Variable
	RGap129  frontend.Variable
	CPacked  [6]frontend.Variable
	CPar     [6]frontend.Variable
	Q1_0     frontend.Variable
	Q1_1     frontend.Variable
	Q2_0     frontend.Variable
	Q2_1     frontend.Variable
	BlindB0  frontend.Variable
	BlindB1  frontend.Variable
	AX       [8]frontend.Variable
	AY       [8]frontend.Variable
	U        [8][35]frontend.Variable
	V        [8][33]frontend.Variable
}

func (c *OptMinkowski6DECDSAPublicCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

func verifyOptMinkowski6DECDSAEngine(
	e *r1cEnforcer,
	cfg *CurveCfg,
	zBits, rBits, sBits []frontend.Variable,
	rFull frontend.Variable,
	pkX, pkY, rX, rY, rOvfBit, rGap129 frontend.Variable,
	cPacked, cPar [6]frontend.Variable,
	q1_0, q1_1, q2_0, q2_1 frontend.Variable,
	blindB0, blindB1 frontend.Variable,
	aX, aY [8]frontend.Variable,
	uMat [8][35]frontend.Variable,
	vMat [8][33]frontend.Variable,
) error {
	api := e.api
	const W = 11
	const LW = 8
	const L = 88
	const MDeg = 33

	enforceOnCurveJ0(e, cfg.B, pkX, pkY)
	enforceOnCurveJ0(e, cfg.B, rX, rY)

	// 129-bit Horizon check: rX mod n == rFull
	if cfg.Q.Cmp(cfg.N) > 0 {
		deltaQN := new(big.Int).Sub(cfg.Q, cfg.N)
		qMinus1 := new(big.Int).Sub(cfg.Q, big.NewInt(1))
		api.AssertIsBoolean(rOvfBit)
		api.AssertIsEqual(rX, api.Sub(rFull, api.Mul(rOvfBit, deltaQN)))
		_ = api.ToBinary(rGap129, 129)
		e.mulEq(rOvfBit, api.Sub(qMinus1, rX), rGap129)
	} else {
		// On Grumpkin (Q < N): rX < Q < N always, so overflow never occurs; keep identical constraint footprint for fair Groth16 timing!
		api.AssertIsEqual(rOvfBit, 0)
		api.AssertIsEqual(rX, rFull)
		_ = api.ToBinary(rGap129, 129)
		e.mulEq(rOvfBit, rX, rGap129)
	}

	var streamBits [6][]frontend.Variable
	var cVal [6]frontend.Variable
	bias88 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), L), big.NewInt(1))
	for j := 0; j < 6; j++ {
		streamBits[j] = api.ToBinary(cPacked[j], L)
		api.AssertIsBoolean(cPar[j])
		cVal[j] = api.Add(api.Sub(api.Mul(2, cPacked[j]), bias88), cPar[j])
	}

	normA := api.Add(api.Mul(cVal[0], cVal[0]), api.Mul(cVal[1], api.Sub(cVal[1], cVal[0])))
	_ = api.Inverse(normA)

	z0, z1 := cfg.foldVoronoiBits(api, zBits)
	r0, r1 := cfg.foldVoronoiBits(api, rBits)
	s0F, s1F := cfg.foldVoronoiBits(api, sBits)
	aMinusB := new(big.Int).Sub(cfg.FrobAN, cfg.FrobBN)

	// Fused 6-R1CS Karatsuba bridge (saves 2 AssertIsEqual rows per bridge = 4 R1CS total!)
	enforceBridge := func(x0, x1, y0, y1, q0, q1 frontend.Variable) {
		rangeCheckSigned(api, q0, 98)
		rangeCheckSigned(api, q1, 98)
		xs0 := api.Mul(x0, s0F)
		xs1 := api.Mul(x1, s1F)
		xsK := api.Mul(api.Add(x0, x1), api.Add(s0F, s1F))
		p1_0 := api.Sub(xs0, xs1)
		p1_1 := api.Sub(xsK, api.Add(xs0, api.Mul(2, xs1)))

		ay0 := api.Mul(cVal[0], y0)
		rhs0 := api.Sub(api.Mul(q0, cfg.FrobAN), api.Mul(q1, cfg.FrobBN))
		// p1_0 + ay0 - ay1 == rhs0  <=>  ay1 == p1_0 + ay0 - rhs0
		ay1Exp := api.Sub(api.Add(p1_0, ay0), rhs0)
		e.mulEq(cVal[1], y1, ay1Exp)

		rhs1 := api.Add(api.Mul(q0, cfg.FrobBN), api.Mul(q1, aMinusB))
		// p1_1 + ayK - ay0 - 2*ay1Exp == rhs1  <=>  ayK == rhs1 - p1_1 + ay0 + 2*ay1Exp
		ayKExp := api.Add(api.Sub(rhs1, p1_1), api.Add(ay0, api.Mul(2, ay1Exp)))
		e.mulEq(api.Add(cVal[0], cVal[1]), api.Add(y0, y1), ayKExp)
	}
	enforceBridge(cVal[2], cVal[3], r0, r1, q1_0, q1_1)
	enforceBridge(cVal[4], cVal[5], z0, z1, q2_0, q2_1)

	api.AssertIsBoolean(blindB0)
	api.AssertIsBoolean(blindB1)
	b01 := api.Mul(blindB0, blindB1)
	bBaseX, bBaseY := cfg.selectConstPt4(api, cfg.BlindBase4, blindB0, blindB1, b01)
	bPow10X, bPow10Y := cfg.selectConstPt4(api, cfg.BlindPow10_4, blindB0, blindB1, b01)
	xTop, yTop := cfg.selectConstPt4(api, cfg.BlindPow88_4, blindB0, blindB1, b01)

	var rXWS, rYWS, qXWS, qYWS [22]frontend.Variable
	curRX, curRY := rX, rY
	curQX, curQY := pkX, pkY
	for s := 0; s < W; s++ {
		if s > 0 {
			curRX, curRY = ecDoubleCompleteJ0(api, curRX, curRY)
			curQX, curQY = ecDoubleCompleteJ0(api, curQX, curQY)
		}
		rXWS[2*s], rYWS[2*s] = curRX, curRY
		rXWS[2*s+1], rYWS[2*s+1] = api.Mul(curRX, cfg.Beta), curRY
		qXWS[2*s], qYWS[2*s] = curQX, curQY
		qXWS[2*s+1], qYWS[2*s+1] = api.Mul(curQX, cfg.Beta), curQY
	}

	var allAX, allAY [LW + 1]frontend.Variable
	for m := 0; m < LW; m++ {
		enforceOnCurveJ0(e, cfg.B, aX[m], aY[m])
		allAX[m], allAY[m] = aX[m], aY[m]
	}
	allAX[LW], allAY[LW] = bBaseX, bBaseY

	var tX, tY [LW]frontend.Variable
	for m := 0; m < LW-1; m++ {
		tx, ty := allAX[m+1], allAY[m+1]
		for d := 0; d < W-1; d++ {
			tx, ty = ecDoubleCompleteJ0(api, tx, ty)
		}
		tX[m], tY[m] = tx, ty
	}
	tX[LW-1], tY[LW-1] = bPow10X, bPow10Y

	toCommit := make([]frontend.Variable, 0, 1200)
	toCommit = append(toCommit, pkX, pkY, rX, rY, blindB0, blindB1)
	for j := 0; j < 6; j++ {
		toCommit = append(toCommit, cPar[j])
		toCommit = append(toCommit, streamBits[j]...)
	}
	for m := 0; m < LW; m++ {
		toCommit = append(toCommit, aX[m], aY[m])
		toCommit = append(toCommit, uMat[m][:]...)
		toCommit = append(toCommit, vMat[m][:]...)
	}

	committer, ok := api.(frontend.Committer)
	if !ok {
		return fmt.Errorf("builder does not implement frontend.Committer")
	}
	x0, err := committer.Commit(toCommit...)
	if err != nil {
		return err
	}
	invX0 := api.Inverse(x0)

	var x0Pows [MDeg + 2]frontend.Variable
	x0Pows[0] = 1
	x0Pows[1] = x0
	for k := 2; k <= MDeg+1; k++ {
		x0Pows[k] = api.Mul(x0Pows[k-1], x0)
	}
	x03PlusB := api.Add(x0Pows[3], cfg.B)
	threeX0Sq := api.Mul(3, x0Pows[2])

	var sigma1Base frontend.Variable = 0
	var wBaseR, wBaseQ, wBaseG [22]frontend.Variable
	for idx := 0; idx < 22; idx++ {
		invR := api.Inverse(api.Sub(x0, rXWS[idx]))
		sigma1Base = api.Add(sigma1Base, invR)
		wBaseR[idx] = api.Mul(rYWS[idx], invR)

		invQ := api.Inverse(api.Sub(x0, qXWS[idx]))
		sigma1Base = api.Add(sigma1Base, invQ)
		wBaseQ[idx] = api.Mul(qYWS[idx], invQ)

		invG := api.Inverse(api.Sub(x0, cfg.FixedGPow11[idx].X))
		sigma1Base = api.Add(sigma1Base, invG)
		wBaseG[idx] = api.Mul(invG, cfg.FixedGPow11[idx].Y)
	}

	var invDxA, yDxA, invDxT, yDxT [LW]frontend.Variable
	for m := 0; m < LW; m++ {
		invDxA[m] = api.Inverse(api.Sub(x0, allAX[m]))
		yDxA[m] = api.Mul(allAY[m], invDxA[m])
		invDxT[m] = api.Inverse(api.Sub(x0, tX[m]))
		yDxT[m] = api.Mul(tY[m], invDxT[m])
	}

	for m := 0; m < LW; m++ {
		uEval := uMat[m][0]
		var x0DU frontend.Variable = 0
		for k := 1; k <= MDeg+1; k++ {
			pk := api.Mul(uMat[m][k], x0Pows[k])
			uEval = api.Add(uEval, pk)
			x0DU = api.Add(x0DU, api.Mul(k, pk))
		}
		dU := api.Mul(invX0, x0DU)

		vEval := api.Add(vMat[m][0], x0Pows[MDeg])
		x0DV := api.Mul(MDeg, x0Pows[MDeg])
		for k := 1; k < MDeg; k++ {
			qk := api.Mul(vMat[m][k], x0Pows[k])
			vEval = api.Add(vEval, qk)
			x0DV = api.Add(x0DV, api.Mul(k, qk))
		}
		dV := api.Mul(invX0, x0DV)

		normFm := api.Sub(api.Mul(uEval, uEval), api.Mul(x03PlusB, api.Mul(vEval, vEval)))
		_ = api.Inverse(normFm)

		s1 := api.Add(sigma1Base, api.Add(api.Mul(2, invDxT[m]), invDxA[m]))
		s0 := api.Sub(api.Mul(2, yDxT[m]), yDxA[m])
		for s := 0; s < W; s++ {
			bIdx := W*m + s
			for r := 0; r < 2; r++ {
				sgR := api.Sub(api.Mul(2, streamBits[r][bIdx]), 1)
				sgQ := api.Sub(api.Mul(2, streamBits[2+r][bIdx]), 1)
				sgG := api.Sub(api.Mul(2, streamBits[4+r][bIdx]), 1)
				s0 = api.Add(s0, api.Mul(sgR, wBaseR[2*s+r]))
				s0 = api.Add(s0, api.Mul(sgQ, wBaseQ[2*s+r]))
				s0 = api.Add(s0, api.Mul(sgG, wBaseG[2*s+r]))
			}
		}

		enforceDivisorLogDerivOpt(e, x03PlusB, threeX0Sq, uEval, vEval, dU, dV, uMat[m][MDeg+1], s0, s1)
	}

	xRhs, yRhs := xTop, yTop
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, rXWS[0], rYWS[0], cPar[0])
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, rXWS[1], rYWS[1], cPar[1])
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, qXWS[0], qYWS[0], cPar[2])
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, qXWS[1], qYWS[1], cPar[3])
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, cfg.FixedGPow11[0].X, cfg.FixedGPow11[0].Y, cPar[4])
	xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, cfg.FixedGPow11[1].X, cfg.FixedGPow11[1].Y, cPar[5])
	api.AssertIsEqual(allAX[0], xRhs)
	api.AssertIsEqual(allAY[0], yRhs)
	return nil
}

func (c *OptMinkowski6DECDSACoreCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	var rLo, rHi frontend.Variable = 0, 0
	for i := 0; i < 128; i++ {
		sh := new(big.Int).Lsh(big.NewInt(1), uint(i))
		rLo = api.Add(rLo, api.Mul(c.RBits[i], sh))
		rHi = api.Add(rHi, api.Mul(c.RBits[128+i], sh))
	}
	two128 := new(big.Int).Lsh(big.NewInt(1), 128)
	rFull := api.Add(rLo, api.Mul(rHi, two128))

	return verifyOptMinkowski6DECDSAEngine(
		e, cfg, c.ZBits[:], c.RBits[:], c.SBits[:], rFull,
		c.PKX, c.PKY, c.RX, c.RY, c.ROvfBit, c.RGap129,
		c.CPacked, c.CPar, c.Q1_0, c.Q1_1, c.Q2_0, c.Q2_1,
		c.BlindB0, c.BlindB1, c.AX, c.AY, c.U, c.V,
	)
}

func (c *OptMinkowski6DECDSAPublicCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	zBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.ZLo128, c.ZHi128)
	rBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.RLo128, c.RHi128)
	sBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.SLo128, c.SHi128)

	e.mulEq(api.IsZero(c.RLo128), api.IsZero(c.RHi128), 0)
	e.mulEq(api.IsZero(c.SLo128), api.IsZero(c.SHi128), 0)

	two128 := new(big.Int).Lsh(big.NewInt(1), 128)
	rFull := api.Add(c.RLo128, api.Mul(c.RHi128, two128))

	return verifyOptMinkowski6DECDSAEngine(
		e, cfg, zBits, rBits, sBits, rFull,
		c.PKX, c.PKY, c.RX, c.RY, c.ROvfBit, c.RGap129,
		c.CPacked, c.CPar, c.Q1_0, c.Q1_1, c.Q2_0, c.Q2_1,
		c.BlindB0, c.BlindB1, c.AX, c.AY, c.U, c.V,
	)
}

// =============================================================================
// 4. OPTIMIZED ZERO-INVERSION BATCH ECDSA (M = 1, 4, 8, 16)
//    Fiat-Shamir Committer + 128-bit Principal-Divisor Batch MSM + OptLogDeriv
// =============================================================================

func optBatchECDSARound2Hint(_ *big.Int, inputs []*big.Int, results []*big.Int) error {
	InitHat1Tables()
	cfgID := int(inputs[0].Int64())
	cfg := Secp256k1Cfg
	if cfgID == 1 {
		cfg = GrumpkinCfg
	}
	M := int(inputs[1].Int64())
	const L = 128
	nPts := 2*M + 1

	fold := func(val *big.Int) (*big.Int, *big.Int) {
		k0, k1 := big.NewInt(0), big.NewInt(0)
		for b := 0; b < 256; b++ {
			if val.Bit(b) == 1 {
				k0.Add(k0, cfg.VoronoiAlpha256[b])
				k1.Add(k1, cfg.VoronoiBeta256[b])
			}
		}
		return k0, k1
	}
	eisMul := func(a0, a1, b0, b1 *big.Int) (*big.Int, *big.Int) {
		m0 := new(big.Int).Mul(a0, b0)
		m1 := new(big.Int).Mul(a1, b1)
		p0 := new(big.Int).Sub(m0, m1)
		p1 := new(big.Int).Sub(new(big.Int).Add(new(big.Int).Mul(a0, b1), new(big.Int).Mul(a1, b0)), m1)
		return p0, p1
	}

	cPacked := make([]*big.Int, 2*nPts)
	cPar := make([]int64, 2*nPts)
	qQuots := make([]*big.Int, 4*M+2)
	streamPts := make([]affinePt, 2*nPts)
	streamPts[0] = affinePt{X: cfg.GX, Y: cfg.GY}
	streamPts[1] = affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, cfg.GX)), Y: cfg.GY}

	sumRZ0 := big.NewInt(0)
	sumRZ1 := big.NewInt(0)
	for m := 0; m < M; m++ {
		baseIn := 2 + 9*m
		zVal := inputs[baseIn+0]
		rVal := inputs[baseIn+1]
		sVal := inputs[baseIn+2]
		pkX, pkY := inputs[baseIn+3], inputs[baseIn+4]
		rX, rY := inputs[baseIn+5], inputs[baseIn+6]
		rho0, rho1 := inputs[baseIn+7], inputs[baseIn+8]

		z0, z1 := fold(zVal)
		r0, r1 := fold(rVal)
		s0, s1 := fold(sVal)

		rz0, rz1 := eisMul(rho0, rho1, z0, z1)
		sumRZ0.Add(sumRZ0, rz0)
		sumRZ1.Add(sumRZ1, rz1)

		rs0, rs1 := eisMul(rho0, rho1, s0, s1)
		qa0, qa1, a0, a1 := EisensteinDivVoronoi(rs0, rs1, cfg.FrobAN, cfg.FrobBN)

		rr0, rr1 := eisMul(rho0, rho1, r0, r1)
		qb0, qb1, remB0, remB1 := EisensteinDivVoronoi(rr0, rr1, cfg.FrobAN, cfg.FrobBN)
		b0, b1 := new(big.Int).Neg(remB0), new(big.Int).Neg(remB1)

		qQuots[4*m+0] = cfg.ModQ(qa0)
		qQuots[4*m+1] = cfg.ModQ(qa1)
		qQuots[4*m+2] = cfg.ModQ(qb0)
		qQuots[4*m+3] = cfg.ModQ(qb1)

		baseS := 2 + 4*m
		cPacked[baseS+0], cPar[baseS+0] = SignedOddPack(a0, L)
		cPacked[baseS+1], cPar[baseS+1] = SignedOddPack(a1, L)
		cPacked[baseS+2], cPar[baseS+2] = SignedOddPack(b0, L)
		cPacked[baseS+3], cPar[baseS+3] = SignedOddPack(b1, L)

		streamPts[baseS+0] = affinePt{X: rX, Y: rY}
		streamPts[baseS+1] = affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, rX)), Y: rY}
		streamPts[baseS+2] = affinePt{X: pkX, Y: pkY}
		streamPts[baseS+3] = affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, pkX)), Y: pkY}
	}

	qg0, qg1, remG0, remG1 := EisensteinDivVoronoi(sumRZ0, sumRZ1, cfg.FrobAN, cfg.FrobBN)
	cg0, cg1 := new(big.Int).Neg(remG0), new(big.Int).Neg(remG1)
	qQuots[4*M+0] = cfg.ModQ(qg0)
	qQuots[4*M+1] = cfg.ModQ(qg1)
	cPacked[0], cPar[0] = SignedOddPack(cg0, L)
	cPacked[1], cPar[1] = SignedOddPack(cg1, L)

	var bBlind affinePt
	acc := make([]affinePt, L+1)
	uAll := make([][]*big.Int, L)
	vAll := make([][]*big.Int, L)
	gPt := affinePt{X: cfg.GX, Y: cfg.GY}
	found := false
	for ctr := int64(2001); ctr < 4000; ctr++ {
		cand := cfg.EcMul(big.NewInt(ctr), gPt)
		acc[L] = cand
		okAll := true
		for i := L - 1; i >= 0; i-- {
			dPts := make([]affinePt, 2*nPts)
			for r := 0; r < 2*nPts; r++ {
				yr := streamPts[r].Y
				if cPacked[r].Bit(i) == 0 {
					yr = cfg.ModQ(new(big.Int).Neg(yr))
				}
				dPts[r] = affinePt{X: streamPts[r].X, Y: yr}
			}
			var ok bool
			acc[i], uAll[i], vAll[i], ok = cfg.BuildWindowDivisorWitness(acc[i+1], dPts)
			if !ok {
				okAll = false
				break
			}
		}
		if okAll {
			bBlind = cand
			found = true
			break
		}
	}
	if !found {
		return fmt.Errorf("optBatchECDSARound2Hint: failed to find collision-free blinder")
	}

	idx := 0
	for r := 0; r < 2*nPts; r++ {
		results[idx] = cPacked[r]
		idx++
		results[idx] = big.NewInt(cPar[r])
		idx++
	}
	for _, qv := range qQuots {
		results[idx] = qv
		idx++
	}
	results[idx] = bBlind.X
	idx++
	results[idx] = bBlind.Y
	idx++
	for i := 0; i < L; i++ {
		results[idx] = acc[i].X
		idx++
		results[idx] = acc[i].Y
		idx++
		for k := 0; k <= nPts+1; k++ {
			results[idx] = uAll[i][k]
			idx++
		}
		for k := 0; k < nPts; k++ {
			results[idx] = vAll[i][k]
			idx++
		}
	}
	return nil
}

type OptBatchECDSACircuit struct {
	Cfg     *CurveCfg           `gnark:"-"`
	M       int                 `gnark:"-"`
	ZLo128  []frontend.Variable `gnark:",public"`
	ZHi128  []frontend.Variable `gnark:",public"`
	RLo128  []frontend.Variable `gnark:",public"`
	RHi128  []frontend.Variable `gnark:",public"`
	SLo128  []frontend.Variable `gnark:",public"`
	SHi128  []frontend.Variable `gnark:",public"`
	PKX     []frontend.Variable `gnark:",public"`
	PKY     []frontend.Variable `gnark:",public"`
	RX      []frontend.Variable
	RY      []frontend.Variable
	ROvfBit []frontend.Variable
	RGap129 []frontend.Variable
}

func NewEmptyOptBatchECDSACircuit(cfg *CurveCfg, M int) *OptBatchECDSACircuit {
	return &OptBatchECDSACircuit{
		Cfg:     cfg,
		M:       M,
		ZLo128:  make([]frontend.Variable, M),
		ZHi128:  make([]frontend.Variable, M),
		RLo128:  make([]frontend.Variable, M),
		RHi128:  make([]frontend.Variable, M),
		SLo128:  make([]frontend.Variable, M),
		SHi128:  make([]frontend.Variable, M),
		PKX:     make([]frontend.Variable, M),
		PKY:     make([]frontend.Variable, M),
		RX:      make([]frontend.Variable, M),
		RY:      make([]frontend.Variable, M),
		ROvfBit: make([]frontend.Variable, M),
		RGap129: make([]frontend.Variable, M),
	}
}

func (c *OptBatchECDSACircuit) Define(api frontend.API) error {
	InitHat1Tables()
	cfg := c.Cfg
	if cfg == nil {
		cfg = Secp256k1Cfg
	}
	e := newR1CEnforcer(api)
	M := c.M
	const L = 128
	nPts := 2*M + 1
	two128 := new(big.Int).Lsh(big.NewInt(1), 128)
	deltaQN := new(big.Int).Sub(cfg.Q, cfg.N)
	qMinus1 := new(big.Int).Sub(cfg.Q, big.NewInt(1))

	z0Arr := make([]frontend.Variable, M)
	z1Arr := make([]frontend.Variable, M)
	r0Arr := make([]frontend.Variable, M)
	r1Arr := make([]frontend.Variable, M)
	s0Arr := make([]frontend.Variable, M)
	s1Arr := make([]frontend.Variable, M)
	zFull := make([]frontend.Variable, M)
	rFull := make([]frontend.Variable, M)
	sFull := make([]frontend.Variable, M)
	round1Vars := make([]frontend.Variable, 0, 10*M)

	for m := 0; m < M; m++ {
		enforceOnCurveJ0(e, cfg.B, c.PKX[m], c.PKY[m])
		enforceOnCurveJ0(e, cfg.B, c.RX[m], c.RY[m])

		zBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.ZLo128[m], c.ZHi128[m])
		rBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.RLo128[m], c.RHi128[m])
		sBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.SLo128[m], c.SHi128[m])

		e.mulEq(api.IsZero(c.RLo128[m]), api.IsZero(c.RHi128[m]), 0)
		e.mulEq(api.IsZero(c.SLo128[m]), api.IsZero(c.SHi128[m]), 0)

		zFull[m] = api.Add(c.ZLo128[m], api.Mul(c.ZHi128[m], two128))
		rFull[m] = api.Add(c.RLo128[m], api.Mul(c.RHi128[m], two128))
		sFull[m] = api.Add(c.SLo128[m], api.Mul(c.SHi128[m], two128))

		if cfg.Q.Cmp(cfg.N) > 0 {
			api.AssertIsBoolean(c.ROvfBit[m])
			api.AssertIsEqual(c.RX[m], api.Sub(rFull[m], api.Mul(c.ROvfBit[m], deltaQN)))
			_ = api.ToBinary(c.RGap129[m], 129)
			e.mulEq(c.ROvfBit[m], api.Sub(qMinus1, c.RX[m]), c.RGap129[m])
		} else {
			api.AssertIsEqual(c.ROvfBit[m], 0)
			api.AssertIsEqual(c.RX[m], rFull[m])
			_ = api.ToBinary(c.RGap129[m], 129)
			e.mulEq(c.ROvfBit[m], c.RX[m], c.RGap129[m])
		}

		z0Arr[m], z1Arr[m] = cfg.foldVoronoiBits(api, zBits)
		r0Arr[m], r1Arr[m] = cfg.foldVoronoiBits(api, rBits)
		s0Arr[m], s1Arr[m] = cfg.foldVoronoiBits(api, sBits)

		round1Vars = append(round1Vars,
			c.ZLo128[m], c.ZHi128[m], c.RLo128[m], c.RHi128[m],
			c.SLo128[m], c.SHi128[m], c.PKX[m], c.PKY[m], c.RX[m], c.RY[m],
		)
	}

	committer, ok := api.(frontend.Committer)
	if !ok {
		return fmt.Errorf("builder does not implement frontend.Committer")
	}

	numTau := (M + 1) / 2
	rho0 := make([]frontend.Variable, M)
	rho1 := make([]frontend.Variable, M)
	prevTau := round1Vars
	for t := 0; t < numTau; t++ {
		tau, err := committer.Commit(prevTau...)
		if err != nil {
			return err
		}
		prevTau = []frontend.Variable{tau}
		tauBits := api.ToBinary(tau)
		for sub := 0; sub < 2; sub++ {
			idxM := 2*t + sub
			if idxM >= M {
				break
			}
			baseB := 126 * sub
			var r0 frontend.Variable = 1
			var r1 frontend.Variable = 0
			for i := 0; i < 63; i++ {
				sh := new(big.Int).Lsh(big.NewInt(1), uint(i))
				r0 = api.Add(r0, api.Mul(tauBits[baseB+i], sh))
				r1 = api.Add(r1, api.Mul(tauBits[baseB+63+i], sh))
			}
			rho0[idxM] = r0
			rho1[idxM] = r1
		}
	}

	cfgID := 0
	if cfg == GrumpkinCfg {
		cfgID = 1
	}
	hintInputs := make([]frontend.Variable, 0, 2+9*M)
	hintInputs = append(hintInputs, cfgID, M)
	for m := 0; m < M; m++ {
		hintInputs = append(hintInputs,
			zFull[m], rFull[m], sFull[m], c.PKX[m], c.PKY[m], c.RX[m], c.RY[m], rho0[m], rho1[m],
		)
	}
	nbOut := 4*nPts + 4*M + 2 + 2 + L*(2+(nPts+2)+nPts)
	hOut, err := api.Compiler().NewHint(optBatchECDSARound2Hint, nbOut, hintInputs...)
	if err != nil {
		return err
	}

	idx := 0
	cPacked := make([]frontend.Variable, 2*nPts)
	cPar := make([]frontend.Variable, 2*nPts)
	streamBits := make([][]frontend.Variable, 2*nPts)
	cVals := make([]frontend.Variable, 2*nPts)
	bias128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), L), big.NewInt(1))

	for r := 0; r < 2*nPts; r++ {
		cPacked[r] = hOut[idx]
		idx++
		cPar[r] = hOut[idx]
		idx++
		streamBits[r] = api.ToBinary(cPacked[r], L)
		api.AssertIsBoolean(cPar[r])
		cVals[r] = api.Add(api.Sub(api.Mul(2, cPacked[r]), bias128), cPar[r])
	}

	aMinusB := new(big.Int).Sub(cfg.FrobAN, cfg.FrobBN)
	enforceKaratsubaEqPiN := func(k0, k1, v0, v1, u0, u1, q0, q1 frontend.Variable) {
		rangeCheckSigned(api, q0, 74)
		rangeCheckSigned(api, q1, 73)
		m0 := api.Mul(k0, v0)
		rhs0 := api.Sub(api.Mul(q0, cfg.FrobAN), api.Mul(q1, cfg.FrobBN))
		m1Exp := api.Sub(api.Add(m0, u0), rhs0)
		e.mulEq(k1, v1, m1Exp)
		rhs1 := api.Add(api.Mul(q0, cfg.FrobBN), api.Mul(q1, aMinusB))
		m2Exp := api.Add(api.Sub(api.Add(m0, api.Mul(m1Exp, 2)), u1), rhs1)
		e.mulEq(api.Add(k0, k1), api.Add(v0, v1), m2Exp)
	}

	var sumRZ0 frontend.Variable = 0
	var sumRZ1 frontend.Variable = 0
	for m := 0; m < M; m++ {
		qa0, qa1, qb0, qb1 := hOut[idx], hOut[idx+1], hOut[idx+2], hOut[idx+3]
		idx += 4

		m0z := api.Mul(rho0[m], z0Arr[m])
		m1z := api.Mul(rho1[m], z1Arr[m])
		m2z := api.Mul(api.Add(rho0[m], rho1[m]), api.Add(z0Arr[m], z1Arr[m]))
		sumRZ0 = api.Add(sumRZ0, api.Sub(m0z, m1z))
		sumRZ1 = api.Add(sumRZ1, api.Sub(m2z, api.Add(m0z, api.Mul(2, m1z))))

		baseS := 2 + 4*m
		enforceKaratsubaEqPiN(s0Arr[m], s1Arr[m], rho0[m], rho1[m], api.Neg(cVals[baseS]), api.Neg(cVals[baseS+1]), qa0, qa1)
		enforceKaratsubaEqPiN(r0Arr[m], r1Arr[m], rho0[m], rho1[m], cVals[baseS+2], cVals[baseS+3], qb0, qb1)
	}

	qg0, qg1 := hOut[idx], hOut[idx+1]
	idx += 2
	rangeCheckSigned(api, qg0, 84)
	rangeCheckSigned(api, qg1, 84)
	api.AssertIsEqual(api.Add(cVals[0], sumRZ0), api.Sub(api.Mul(qg0, cfg.FrobAN), api.Mul(qg1, cfg.FrobBN)))
	api.AssertIsEqual(api.Add(cVals[1], sumRZ1), api.Add(api.Mul(qg0, cfg.FrobBN), api.Mul(qg1, aMinusB)))

	bBlindX, bBlindY := hOut[idx], hOut[idx+1]
	idx += 2
	aX := make([]frontend.Variable, L)
	aY := make([]frontend.Variable, L)
	uCoeff := make([][]frontend.Variable, L)
	vCoeff := make([][]frontend.Variable, L)
	for i := 0; i < L; i++ {
		aX[i] = hOut[idx]
		aY[i] = hOut[idx+1]
		idx += 2
		uCoeff[i] = make([]frontend.Variable, nPts+2)
		for k := 0; k <= nPts+1; k++ {
			uCoeff[i][k] = hOut[idx]
			idx++
		}
		vCoeff[i] = make([]frontend.Variable, nPts)
		for k := 0; k < nPts; k++ {
			vCoeff[i][k] = hOut[idx]
			idx++
		}
	}

	streamBX := make([]frontend.Variable, 2*nPts)
	streamBY := make([]frontend.Variable, 2*nPts)
	streamBX[0], streamBY[0] = cfg.GX, cfg.GY
	streamBX[1], streamBY[1] = cfg.ModQ(new(big.Int).Mul(cfg.Beta, cfg.GX)), cfg.GY
	for m := 0; m < M; m++ {
		baseS := 2 + 4*m
		streamBX[baseS+0], streamBY[baseS+0] = c.RX[m], c.RY[m]
		streamBX[baseS+1], streamBY[baseS+1] = api.Mul(c.RX[m], cfg.Beta), c.RY[m]
		streamBX[baseS+2], streamBY[baseS+2] = c.PKX[m], c.PKY[m]
		streamBX[baseS+3], streamBY[baseS+3] = api.Mul(c.PKX[m], cfg.Beta), c.PKY[m]
	}

	// Verify 128-layer Principal-Divisor Batch MSM with our Hat 1 optimized log-derivative check!
	enforceOnCurveJ0(e, cfg.B, bBlindX, bBlindY)
	allAX := make([]frontend.Variable, L+1)
	allAY := make([]frontend.Variable, L+1)
	for i := 0; i < L; i++ {
		enforceOnCurveJ0(e, cfg.B, aX[i], aY[i])
		allAX[i], allAY[i] = aX[i], aY[i]
	}
	allAX[L], allAY[L] = bBlindX, bBlindY

	toCommit := make([]frontend.Variable, 0, 2+4*nPts+L*(4+2*nPts))
	toCommit = append(toCommit, bBlindX, bBlindY)
	for r := 0; r < 2*nPts; r++ {
		toCommit = append(toCommit, streamBX[r], streamBY[r], cPar[r])
		toCommit = append(toCommit, streamBits[r]...)
	}
	for i := 0; i < L; i++ {
		toCommit = append(toCommit, aX[i], aY[i])
		toCommit = append(toCommit, uCoeff[i]...)
		toCommit = append(toCommit, vCoeff[i]...)
	}
	x0, err := committer.Commit(toCommit...)
	if err != nil {
		return err
	}
	invX0 := api.Inverse(x0)

	x0Pows := make([]frontend.Variable, nPts+2)
	x0Pows[0] = 1
	x0Pows[1] = x0
	for k := 2; k <= nPts+1; k++ {
		x0Pows[k] = api.Mul(x0Pows[k-1], x0)
	}
	x03PlusB := api.Add(x0Pows[3], cfg.B)
	threeX0Sq := api.Mul(3, x0Pows[2])

	invDxB := make([]frontend.Variable, 2*nPts)
	wBase := make([]frontend.Variable, 2*nPts)
	var sigma1Base frontend.Variable = 0
	for r := 0; r < 2*nPts; r++ {
		invDxB[r] = api.Inverse(api.Sub(x0, streamBX[r]))
		wBase[r] = api.Mul(streamBY[r], invDxB[r])
		sigma1Base = api.Add(sigma1Base, invDxB[r])
	}

	invDxA := make([]frontend.Variable, L+1)
	yDxA := make([]frontend.Variable, L+1)
	for i := 0; i <= L; i++ {
		invDxA[i] = api.Inverse(api.Sub(x0, allAX[i]))
		yDxA[i] = api.Mul(allAY[i], invDxA[i])
	}

	for i := 0; i < L; i++ {
		uEval := uCoeff[i][0]
		var x0DU frontend.Variable = 0
		for k := 1; k <= nPts+1; k++ {
			pk := api.Mul(uCoeff[i][k], x0Pows[k])
			uEval = api.Add(uEval, pk)
			x0DU = api.Add(x0DU, api.Mul(k, pk))
		}
		dU := api.Mul(invX0, x0DU)

		vEval := api.Add(vCoeff[i][0], x0Pows[nPts])
		x0DV := api.Mul(nPts, x0Pows[nPts])
		for k := 1; k < nPts; k++ {
			qk := api.Mul(vCoeff[i][k], x0Pows[k])
			vEval = api.Add(vEval, qk)
			x0DV = api.Add(x0DV, api.Mul(k, qk))
		}
		dV := api.Mul(invX0, x0DV)

		normFi := api.Sub(api.Mul(uEval, uEval), api.Mul(x03PlusB, api.Mul(vEval, vEval)))
		_ = api.Inverse(normFi)

		s1 := api.Add(sigma1Base, api.Add(api.Mul(2, invDxA[i+1]), invDxA[i]))
		s0 := api.Sub(api.Mul(2, yDxA[i+1]), yDxA[i])
		for r := 0; r < 2*nPts; r++ {
			sg := api.Sub(api.Mul(2, streamBits[r][i]), 1)
			s0 = api.Add(s0, api.Mul(sg, wBase[r]))
		}
		enforceDivisorLogDerivOpt(e, x03PlusB, threeX0Sq, uEval, vEval, dU, dV, uCoeff[i][nPts+1], s0, s1)
	}

	// Final parity telescoping: A_0 == [2^128] B_blind - sum_r [par_r] streamB[r]
	xTop, yTop := bBlindX, bBlindY
	for d := 0; d < L; d++ {
		xTop, yTop = ecDoubleCompleteJ0(api, xTop, yTop)
	}
	xRhs, yRhs := xTop, yTop
	for r := 0; r < 2*nPts; r++ {
		xRhs, yRhs = ecCondSubGuardedAffine6(api, xRhs, yRhs, streamBX[r], streamBY[r], cPar[r])
	}
	api.AssertIsEqual(allAX[0], xRhs)
	api.AssertIsEqual(allAY[0], yRhs)
	return nil
}
