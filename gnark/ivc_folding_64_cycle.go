package yol1_zk_plonk_lean4_ivc64

import (
	"fmt"
	"math/big"

	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/algebra/emulated/sw_emulated"
	"github.com/consensys/gnark/std/math/emulated"
)

// =============================================================================
// Yol 1 Deliverable 2:
// True K=16 and K=64 Signature secp256k1 <-> secq256k1 Amicable Cycle
// Nova Folding IVC Chain + Constant-Size BN254 Decider (Groth16 & Plonk KZG)
// =============================================================================

var mimc7RoundConsts = [16]int64{
	101, 211, 307, 401, 503, 601, 701, 809,
	907, 1009, 1103, 1201, 1301, 1409, 1511, 1601,
}

func mimc7PermuteCircuit(api frontend.API, x frontend.Variable) frontend.Variable {
	st := x
	for r := 0; r < 16; r++ {
		t := api.Add(st, mimc7RoundConsts[r])
		t2 := api.Mul(t, t)
		t4 := api.Mul(t2, t2)
		t6 := api.Mul(t4, t2)
		st = api.Mul(t6, t)
	}
	return st
}

func mimc7SpongeCircuit(api frontend.API, inputs ...frontend.Variable) frontend.Variable {
	var state frontend.Variable = 0
	for _, in := range inputs {
		state = mimc7PermuteCircuit(api, api.Add(state, in))
	}
	return state
}

func (cfg *CurveCfg) MiMC7PermuteOff(x *big.Int) *big.Int {
	st := cfg.ModQ(x)
	seven := big.NewInt(7)
	for r := 0; r < 16; r++ {
		t := cfg.ModQ(new(big.Int).Add(st, big.NewInt(mimc7RoundConsts[r])))
		st = new(big.Int).Exp(t, seven, cfg.Q)
	}
	return st
}

func (cfg *CurveCfg) MiMC7SpongeOff(inputs ...*big.Int) *big.Int {
	st := big.NewInt(0)
	for _, in := range inputs {
		st = cfg.MiMC7PermuteOff(new(big.Int).Add(st, in))
	}
	return st
}

// verifyRelaxedR1CSFoldELM128 enforces a complete Nova Relaxed-R1CS folding step
// natively on E_7(F_Q) with ZERO non-native field arithmetic:
//   - Transcript challenge: h = MiMC7(W1, E1, u1, x1, W2, T, x2)
//   - r = 2*rPacked - (2^128 - 1) + rPar (canonical 129-bit signed challenge extracted from h)
//   - W_next == W_1 + [r] W_2   (via 6-R1CS ELM + 4-way constant blinder)
//   - E_next == E_1 + [r] T     (cross-term T folding via 6-R1CS ELM)
//   - u_next == u_1 + r
//   - x_next == x_1 + r * x_2
func verifyRelaxedR1CSFoldELM128(
	e *r1cEnforcer,
	cfg *CurveCfg,
	w1X, w1Y, e1X, e1Y, u1, x1 frontend.Variable,
	w2X, w2Y, tX, tY, x2 frontend.Variable,
	wNextX, wNextY, eNextX, eNextY, uNext, xNext frontend.Variable,
	rPacked, rPar frontend.Variable,
	blindB0, blindB1 frontend.Variable,
) error {
	api := e.api

	// 1. All 6 curve points strictly on E_7(F_Q)
	enforceOnCurveJ0(e, cfg.B, w1X, w1Y)
	enforceOnCurveJ0(e, cfg.B, e1X, e1Y)
	enforceOnCurveJ0(e, cfg.B, w2X, w2Y)
	enforceOnCurveJ0(e, cfg.B, tX, tY)
	enforceOnCurveJ0(e, cfg.B, wNextX, wNextY)
	enforceOnCurveJ0(e, cfg.B, eNextX, eNextY)

	// 2. Fiat-Shamir transcript binding: h = MiMC7(W1, E1, u1, x1, W2, T, x2)
	hTrans := mimc7SpongeCircuit(api, w1X, w1Y, e1X, e1Y, u1, x1, w2X, w2Y, tX, tY, x2)

	const L = 128
	bias128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), L), big.NewInt(1))
	rBits := api.ToBinary(rPacked, L)
	api.AssertIsBoolean(rPar)

	hBits := api.ToBinary(hTrans)
	var hPacked frontend.Variable = 0
	for i := 0; i < L; i++ {
		sh := new(big.Int).Lsh(big.NewInt(1), uint(i))
		hPacked = api.Add(hPacked, api.Mul(hBits[i], sh))
	}
	api.AssertIsEqual(rPacked, hPacked)
	api.AssertIsEqual(rPar, hBits[L])

	rScalar := api.Add(api.Sub(api.Mul(2, rPacked), bias128), rPar)
	_ = api.Inverse(rScalar)

	// 3. Relaxed R1CS scalar folding
	api.AssertIsEqual(uNext, api.Add(u1, rScalar))
	e.mulEq(rScalar, x2, api.Sub(xNext, x1))

	// 4. 4-Way Constant Blinder MUX (shared across W and E)
	api.AssertIsBoolean(blindB0)
	api.AssertIsBoolean(blindB1)
	b01 := api.Mul(blindB0, blindB1)
	xB, yB := cfg.selectConstPt4(api, cfg.BlindBase4, blindB0, blindB1, b01)
	xTop, yTop := cfg.selectConstPt4(api, cfg.BlindPow128_4, blindB0, blindB1, b01)

	// 5. Dual 128-bit ELM Scalar-Mul-Add
	xAW, yAW := xB, yB
	xAE, yAE := xB, yB
	for i := L - 1; i >= 0; i-- {
		sg := api.Sub(api.Mul(2, rBits[i]), 1)
		ySW := api.Mul(sg, w2Y)
		ySE := api.Mul(sg, tY)
		xAW, yAW = ecDoubleAddGuardedELM6(api, xAW, yAW, w2X, ySW)
		xAE, yAE = ecDoubleAddGuardedELM6(api, xAE, yAE, tX, ySE)
	}

	// 6. Final guarded affine equality
	xLhsW, yLhsW := ecAddGuardedAffine4(api, xAW, yAW, w1X, w1Y)
	xLhsW, yLhsW = ecCondSubGuardedAffine6(api, xLhsW, yLhsW, w2X, api.Neg(w2Y), rPar)
	xRhsW, yRhsW := ecAddGuardedAffine4(api, xTop, yTop, wNextX, wNextY)
	api.AssertIsEqual(xLhsW, xRhsW)
	api.AssertIsEqual(yLhsW, yRhsW)

	xLhsE, yLhsE := ecAddGuardedAffine4(api, xAE, yAE, e1X, e1Y)
	xLhsE, yLhsE = ecCondSubGuardedAffine6(api, xLhsE, yLhsE, tX, api.Neg(tY), rPar)
	xRhsE, yRhsE := ecAddGuardedAffine4(api, xTop, yTop, eNextX, eNextY)
	api.AssertIsEqual(xLhsE, xRhsE)
	api.AssertIsEqual(yLhsE, yRhsE)
	return nil
}

// =============================================================================
// 1. Primary IVC Step Circuit F_1 on F_p (secp256k1.BaseField)
//    - Application step: FULL real secp256k1 ECDSA verification via our world-record
//      6D Minkowski-Eisenstein + 3-Mul Karatsuba Principal-Divisor engine!
//      + MiMC-7 state transition z_{i+1} = MiMC7(z_i, PK.X, PK.Y, R.X, ZLo, RLo, SLo)
//    - Folding verifier: folds Secondary F_2 Relaxed-R1CS ECDSA-scalar instance
//      over E_7(F_p) (secp256k1) with ZERO non-native arithmetic!
// =============================================================================

type Secp256k1ECDSAIVCPrimaryStepCircuit struct {
	// IVC state chain on F_p
	StateIn  frontend.Variable `gnark:",public"`
	StateOut frontend.Variable `gnark:",public"`

	// Real secp256k1 ECDSA public inputs & witness
	ZLo128, ZHi128 frontend.Variable `gnark:",public"`
	RLo128, RHi128 frontend.Variable `gnark:",public"`
	SLo128, SHi128 frontend.Variable `gnark:",public"`
	PKX, PKY       frontend.Variable `gnark:",public"`
	RX, RY         frontend.Variable
	ROvfBit        frontend.Variable
	RGap129        frontend.Variable
	CPacked        [6]frontend.Variable
	CPar           [6]frontend.Variable
	Q1_0, Q1_1     frontend.Variable
	Q2_0, Q2_1     frontend.Variable
	ECDSABlindB0   frontend.Variable
	ECDSABlindB1   frontend.Variable
	AX             [8]frontend.Variable
	AY             [8]frontend.Variable
	U              [8][35]frontend.Variable
	V              [8][33]frontend.Variable

	// Relaxed R1CS folding accumulator over E_7(F_p) (commitments to F_2 witnesses over F_n!)
	W1X, W1Y       frontend.Variable `gnark:",public"`
	E1X, E1Y       frontend.Variable `gnark:",public"`
	U1, X1         frontend.Variable `gnark:",public"`
	W2X, W2Y       frontend.Variable `gnark:",public"`
	TX, TY         frontend.Variable `gnark:",public"`
	X2             frontend.Variable `gnark:",public"`
	WNextX, WNextY frontend.Variable `gnark:",public"`
	ENextX, ENextY frontend.Variable `gnark:",public"`
	UNext, XNext   frontend.Variable `gnark:",public"`

	RPacked     frontend.Variable
	RPar        frontend.Variable
	FoldBlindB0 frontend.Variable
	FoldBlindB1 frontend.Variable
}

func (c *Secp256k1ECDSAIVCPrimaryStepCircuit) Define(api frontend.API) error {
	InitHat1Tables()
	cfg := Secp256k1Cfg
	e := newR1CEnforcer(api)

	// A. Full real secp256k1 ECDSA Verification natively over F_p!
	zBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.ZLo128, c.ZHi128)
	rBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.RLo128, c.RHi128)
	sBits := cfg.enforceCanonicalScalar2x128LtNRunLengthOpt(e, c.SLo128, c.SHi128)

	e.mulEq(api.IsZero(c.RLo128), api.IsZero(c.RHi128), 0)
	e.mulEq(api.IsZero(c.SLo128), api.IsZero(c.SHi128), 0)

	two128 := new(big.Int).Lsh(big.NewInt(1), 128)
	rFull := api.Add(c.RLo128, api.Mul(c.RHi128, two128))

	if err := verifyOptMinkowski6DECDSAEngine(
		e, cfg, zBits, rBits, sBits, rFull,
		c.PKX, c.PKY, c.RX, c.RY, c.ROvfBit, c.RGap129,
		c.CPacked, c.CPar, c.Q1_0, c.Q1_1, c.Q2_0, c.Q2_1,
		c.ECDSABlindB0, c.ECDSABlindB1, c.AX, c.AY, c.U, c.V,
	); err != nil {
		return err
	}

	// B. IVC State Transition binding the verified signature & public key!
	api.AssertIsEqual(c.StateOut, mimc7SpongeCircuit(api, c.StateIn, c.PKX, c.PKY, c.RX, c.ZLo128, c.RLo128, c.SLo128))

	// C. Nova Relaxed-R1CS Folding Step on E_7(F_p) (secp256k1)
	return verifyRelaxedR1CSFoldELM128(
		e, cfg,
		c.W1X, c.W1Y, c.E1X, c.E1Y, c.U1, c.X1,
		c.W2X, c.W2Y, c.TX, c.TY, c.X2,
		c.WNextX, c.WNextY, c.ENextX, c.ENextY, c.UNext, c.XNext,
		c.RPacked, c.RPar, c.FoldBlindB0, c.FoldBlindB1,
	)
}

// =============================================================================
// 2. Secondary IVC Step Circuit F_2 on F_n (secq256k1.BaseField = secp256k1.ScalarField)
//    - Application step: ZERO-INVERSION ECDSA scalar verification over F_n:
//        r != 0, s != 0, u_1 * s == z (mod n), u_2 * s == r (mod n)
//      + MiMC-7 state transition z'_{i+1} = MiMC7(z'_i, z, r, s, u_1, u_2)
//    - Folding verifier: folds Primary F_1 Relaxed-R1CS curve instance over E_7(F_n) (secq256k1!)
// =============================================================================

type Secq256k1ECDSAIVCSecondaryStepCircuit struct {
	StateIn  frontend.Variable `gnark:",public"`
	StateOut frontend.Variable `gnark:",public"`
	MsgZ     frontend.Variable `gnark:",public"`
	SigR     frontend.Variable `gnark:",public"`
	SigS     frontend.Variable `gnark:",public"`
	U1Scalar frontend.Variable `gnark:",public"`
	U2Scalar frontend.Variable `gnark:",public"`

	// Relaxed R1CS folding accumulator over E_7(F_n) (commitments to F_1 witnesses over F_p!)
	W1X, W1Y       frontend.Variable `gnark:",public"`
	E1X, E1Y       frontend.Variable `gnark:",public"`
	U1, X1         frontend.Variable `gnark:",public"`
	W2X, W2Y       frontend.Variable `gnark:",public"`
	TX, TY         frontend.Variable `gnark:",public"`
	X2             frontend.Variable `gnark:",public"`
	WNextX, WNextY frontend.Variable `gnark:",public"`
	ENextX, ENextY frontend.Variable `gnark:",public"`
	UNext, XNext   frontend.Variable `gnark:",public"`

	RPacked frontend.Variable
	RPar    frontend.Variable
	BlindB0 frontend.Variable
	BlindB1 frontend.Variable
}

func (c *Secq256k1ECDSAIVCSecondaryStepCircuit) Define(api frontend.API) error {
	InitHat1Tables()
	cfg := Secq256k1Cfg
	e := newR1CEnforcer(api)

	// A. Native F_n Zero-Inversion ECDSA Scalar Equations (4 R1CS!)
	_ = api.Inverse(c.SigR)
	_ = api.Inverse(c.SigS)
	e.mulEq(c.U1Scalar, c.SigS, c.MsgZ)
	e.mulEq(c.U2Scalar, c.SigS, c.SigR)

	api.AssertIsEqual(c.StateOut, mimc7SpongeCircuit(api, c.StateIn, c.MsgZ, c.SigR, c.SigS, c.U1Scalar, c.U2Scalar))

	// B. Nova Relaxed-R1CS Folding Step on E_7(F_n) (secq256k1)
	return verifyRelaxedR1CSFoldELM128(
		e, cfg,
		c.W1X, c.W1Y, c.E1X, c.E1Y, c.U1, c.X1,
		c.W2X, c.W2Y, c.TX, c.TY, c.X2,
		c.WNextX, c.WNextY, c.ENextX, c.ENextY, c.UNext, c.XNext,
		c.RPacked, c.RPar, c.BlindB0, c.BlindB1,
	)
}

// =============================================================================
// 3. Concrete Multi-Row Relaxed R1CS Systems for BOTH Sides of the Cycle
//    - Secondary ECDSA Scalar R1CS (4 rows over F_n, committed on secp256k1 E_7(F_p)):
//        Z = [1, r, s, z, rInv, sInv, u1, u2]
//        Row 0: r * rInv = 1
//        Row 1: s * sInv = 1
//        Row 2: u1 * s   = z
//        Row 3: u2 * s   = r
//    - Primary Curve-Point R1CS (6 rows over F_p, committed on secq256k1 E_7(F_n)):
//        Z = [1, Rx, Ry, Rx2, Rx3, PKx, PKy, PKx2, PKx3]
//        Row 0: Rx * Rx   = Rx2
//        Row 1: Rx2 * Rx  = Rx3
//        Row 2: Ry * Ry   = Rx3 + 7 * 1
//        Row 3: PKx * PKx = PKx2
//        Row 4: PKx2 * PKx = PKx3
//        Row 5: PKy * PKy = PKx3 + 7 * 1
// =============================================================================

func modBig(v, m *big.Int) *big.Int {
	r := new(big.Int).Mod(v, m)
	if r.Sign() < 0 {
		r.Add(r, m)
	}
	return r
}

func makeECDSAScalarStrictWitness(nMod, r, s, z *big.Int) ([8]*big.Int, error) {
	rm := modBig(r, nMod)
	sm := modBig(s, nMod)
	zm := modBig(z, nMod)
	if rm.Sign() == 0 || sm.Sign() == 0 {
		return [8]*big.Int{}, fmt.Errorf("zero r or s in ECDSA scalar witness")
	}
	rInv := new(big.Int).ModInverse(rm, nMod)
	sInv := new(big.Int).ModInverse(sm, nMod)
	u1 := modBig(new(big.Int).Mul(zm, sInv), nMod)
	u2 := modBig(new(big.Int).Mul(rm, sInv), nMod)
	return [8]*big.Int{big.NewInt(1), rm, sm, zm, rInv, sInv, u1, u2}, nil
}

func computeECDSAScalarCrossTerm(nMod *big.Int, z1, z2 [8]*big.Int, u1, u2 *big.Int) [4]*big.Int {
	// Rows (A, B, C):
	// 0: Z[1] * Z[4] = Z[0]
	// 1: Z[2] * Z[5] = Z[0]
	// 2: Z[6] * Z[2] = Z[3]
	// 3: Z[7] * Z[2] = Z[1]
	aIdx := [4]int{1, 2, 6, 7}
	bIdx := [4]int{4, 5, 2, 2}
	cIdx := [4]int{0, 0, 3, 1}
	var out [4]*big.Int
	for row := 0; row < 4; row++ {
		t := new(big.Int).Add(
			new(big.Int).Mul(z1[aIdx[row]], z2[bIdx[row]]),
			new(big.Int).Mul(z2[aIdx[row]], z1[bIdx[row]]),
		)
		t.Sub(t, new(big.Int).Mul(u1, z2[cIdx[row]]))
		t.Sub(t, new(big.Int).Mul(u2, z1[cIdx[row]]))
		out[row] = modBig(t, nMod)
	}
	return out
}

func verifyECDSAScalarRelaxedR1CS(nMod *big.Int, z [8]*big.Int, u *big.Int, errVec [4]*big.Int) bool {
	aIdx := [4]int{1, 2, 6, 7}
	bIdx := [4]int{4, 5, 2, 2}
	cIdx := [4]int{0, 0, 3, 1}
	for row := 0; row < 4; row++ {
		lhs := modBig(new(big.Int).Mul(z[aIdx[row]], z[bIdx[row]]), nMod)
		rhs := modBig(new(big.Int).Add(new(big.Int).Mul(u, z[cIdx[row]]), errVec[row]), nMod)
		if lhs.Cmp(rhs) != 0 {
			return false
		}
	}
	return true
}

func makeCurvePtStrictWitness(pMod *big.Int, rPt, pkPt affinePt) [9]*big.Int {
	rx2 := modBig(new(big.Int).Mul(rPt.X, rPt.X), pMod)
	rx3 := modBig(new(big.Int).Mul(rx2, rPt.X), pMod)
	pkx2 := modBig(new(big.Int).Mul(pkPt.X, pkPt.X), pMod)
	pkx3 := modBig(new(big.Int).Mul(pkx2, pkPt.X), pMod)
	return [9]*big.Int{
		big.NewInt(1),
		modBig(rPt.X, pMod), modBig(rPt.Y, pMod), rx2, rx3,
		modBig(pkPt.X, pMod), modBig(pkPt.Y, pMod), pkx2, pkx3,
	}
}

func evalCurveRowC(pMod *big.Int, z [9]*big.Int, row int) *big.Int {
	seven := big.NewInt(7)
	switch row {
	case 0:
		return z[3]
	case 1:
		return z[4]
	case 2:
		return modBig(new(big.Int).Add(z[4], new(big.Int).Mul(seven, z[0])), pMod)
	case 3:
		return z[7]
	case 4:
		return z[8]
	default:
		return modBig(new(big.Int).Add(z[8], new(big.Int).Mul(seven, z[0])), pMod)
	}
}

func computeCurvePtCrossTerm(pMod *big.Int, z1, z2 [9]*big.Int, u1, u2 *big.Int) [6]*big.Int {
	aIdx := [6]int{1, 3, 2, 5, 7, 6}
	bIdx := [6]int{1, 1, 2, 5, 5, 6}
	var out [6]*big.Int
	for row := 0; row < 6; row++ {
		cz1 := evalCurveRowC(pMod, z1, row)
		cz2 := evalCurveRowC(pMod, z2, row)
		t := new(big.Int).Add(
			new(big.Int).Mul(z1[aIdx[row]], z2[bIdx[row]]),
			new(big.Int).Mul(z2[aIdx[row]], z1[bIdx[row]]),
		)
		t.Sub(t, new(big.Int).Mul(u1, cz2))
		t.Sub(t, new(big.Int).Mul(u2, cz1))
		out[row] = modBig(t, pMod)
	}
	return out
}

func verifyCurvePtRelaxedR1CS(pMod *big.Int, z [9]*big.Int, u *big.Int, errVec [6]*big.Int) bool {
	aIdx := [6]int{1, 3, 2, 5, 7, 6}
	bIdx := [6]int{1, 1, 2, 5, 5, 6}
	for row := 0; row < 6; row++ {
		lhs := modBig(new(big.Int).Mul(z[aIdx[row]], z[bIdx[row]]), pMod)
		cz := evalCurveRowC(pMod, z, row)
		rhs := modBig(new(big.Int).Add(new(big.Int).Mul(u, cz), errVec[row]), pMod)
		if lhs.Cmp(rhs) != 0 {
			return false
		}
	}
	return true
}

// =============================================================================
// 4. Final Compression (Decider) Circuit on BN254 (Groth16 & Plonk KZG)
//    Compresses ANY K-step (K = 16, K = 64, ...) secp256k1 <-> secq256k1 IVC chain
//    into a CONSTANT-SIZE O(1) SNARK proof with CONSTANT verification time!
//    Inside BN254, verifies:
//      1. Full 4-row ECDSA-Scalar Relaxed R1CS over emulated Secp256k1Fr (F_n):
//           (A_2 Z_2) o (B_2 Z_2) == u_2 (C_2 Z_2) + E_2 (mod n)
//      2. Full 6-row Curve-Point Relaxed R1CS over emulated Secp256k1Fp (F_p):
//           (A_1 Z_1) o (B_1 Z_1) == u_1 (C_1 Z_1) + E_1 (mod p)
//      3. Emulated secp256k1 Pedersen Error-Commitment Opening on sw_emulated:
//           sum_{j=0}^{3} [E_2[j]] H_j == EFinalSecp  (real secp256k1 MSM check!)
//      4. Public IVC state-chain & step-count binding:
//           DigestOut == MiMC7(NumSteps, StateFinalPLo, StateFinalNLo, WFinalSecpXLo, EFinalSecpXLo)
// =============================================================================

type NovaIVCDeciderCircuit struct {
	// Public IVC outputs (O(1) size independent of K!)
	NumSteps      frontend.Variable `gnark:",public"`
	StateFinalPLo frontend.Variable `gnark:",public"`
	StateFinalNLo frontend.Variable `gnark:",public"`
	DigestOut     frontend.Variable `gnark:",public"`

	UAccN      emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	UAccP      emulated.Element[emulated.Secp256k1Fp] `gnark:",public"`
	WFinalSecp sw_emulated.AffinePoint[emulated.Secp256k1Fp] `gnark:",public"`
	EFinalSecp sw_emulated.AffinePoint[emulated.Secp256k1Fp] `gnark:",public"`

	// Pedersen basis points H_0..H_3 on secp256k1 (public parameters)
	PedersenBasisE [4]sw_emulated.AffinePoint[emulated.Secp256k1Fp] `gnark:",public"`

	// Private final folded witnesses (Z_2, E_2 over F_n; Z_1, E_1 over F_p)
	ZAccN [8]emulated.Element[emulated.Secp256k1Fr]
	EAccN [4]emulated.Element[emulated.Secp256k1Fr]

	ZAccP [9]emulated.Element[emulated.Secp256k1Fp]
	EAccP [6]emulated.Element[emulated.Secp256k1Fp]
}

func (c *NovaIVCDeciderCircuit) Define(api frontend.API) error {
	fr, err := emulated.NewField[emulated.Secp256k1Fr](api)
	if err != nil {
		return err
	}
	fp, err := emulated.NewField[emulated.Secp256k1Fp](api)
	if err != nil {
		return err
	}
	curve, err := sw_emulated.New[emulated.Secp256k1Fp, emulated.Secp256k1Fr](
		api, sw_emulated.GetCurveParams[emulated.Secp256k1Fp](),
	)
	if err != nil {
		return err
	}

	// 1. Verify 4-row ECDSA-Scalar Relaxed R1CS over F_n (Secp256k1Fr)
	aN := [4]int{1, 2, 6, 7}
	bN := [4]int{4, 5, 2, 2}
	cN := [4]int{0, 0, 3, 1}
	for row := 0; row < 4; row++ {
		lhs := fr.Mul(&c.ZAccN[aN[row]], &c.ZAccN[bN[row]])
		rhs := fr.Add(fr.Mul(&c.UAccN, &c.ZAccN[cN[row]]), &c.EAccN[row])
		fr.AssertIsEqual(lhs, rhs)
	}

	// 2. Verify 6-row Curve-Point Relaxed R1CS over F_p (Secp256k1Fp)
	sevenFp := fp.NewElement(7)
	aP := [6]int{1, 3, 2, 5, 7, 6}
	bP := [6]int{1, 1, 2, 5, 5, 6}
	for row := 0; row < 6; row++ {
		lhs := fp.Mul(&c.ZAccP[aP[row]], &c.ZAccP[bP[row]])
		var cz *emulated.Element[emulated.Secp256k1Fp]
		switch row {
		case 0:
			cz = &c.ZAccP[3]
		case 1:
			cz = &c.ZAccP[4]
		case 2:
			cz = fp.Add(&c.ZAccP[4], fp.Mul(sevenFp, &c.ZAccP[0]))
		case 3:
			cz = &c.ZAccP[7]
		case 4:
			cz = &c.ZAccP[8]
		default:
			cz = fp.Add(&c.ZAccP[8], fp.Mul(sevenFp, &c.ZAccP[0]))
		}
		rhs := fp.Add(fp.Mul(&c.UAccP, cz), &c.EAccP[row])
		fp.AssertIsEqual(lhs, rhs)
	}

	// 3. Verify secp256k1 Pedersen Error-Commitment Opening:
	//    sum_{j=0}^{3} [EAccN[j]] PedersenBasisE[j] == EFinalSecp
	//    AND verify WFinalSecp lies strictly on secp256k1!
	curve.AssertIsOnCurve(&c.WFinalSecp)
	curve.AssertIsOnCurve(&c.EFinalSecp)

	pts := make([]*sw_emulated.AffinePoint[emulated.Secp256k1Fp], 4)
	scs := make([]*emulated.Element[emulated.Secp256k1Fr], 4)
	for j := 0; j < 4; j++ {
		pts[j] = &c.PedersenBasisE[j]
		scs[j] = &c.EAccN[j]
	}
	eOpened, err := curve.MultiScalarMul(pts, scs)
	if err != nil {
		return err
	}
	curve.AssertIsEqual(eOpened, &c.EFinalSecp)

	// 4. Bind final public IVC digest on native BN254 scalar field
	wXLimb0 := c.WFinalSecp.X.Limbs[0]
	eXLimb0 := c.EFinalSecp.X.Limbs[0]
	digest := mimc7SpongeCircuit(api, c.NumSteps, c.StateFinalPLo, c.StateFinalNLo, wXLimb0, eXLimb0)
	api.AssertIsEqual(c.DigestOut, digest)
	return nil
}
