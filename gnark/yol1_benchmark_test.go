package yol1_zk_plonk_lean4_ivc64

import (
	"bytes"
	"crypto/rand"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"runtime"
	"testing"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	secp_ecdsa "github.com/consensys/gnark-crypto/ecc/secp256k1/ecdsa"
	"github.com/consensys/gnark/backend/groth16"
	"github.com/consensys/gnark/backend/plonk"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/frontend/cs/scs"
	"github.com/consensys/gnark/std/algebra/emulated/sw_emulated"
	"github.com/consensys/gnark/std/math/emulated"
	"github.com/consensys/gnark/std/signature/ecdsa"
	"github.com/consensys/gnark/test"
	"github.com/consensys/gnark/test/unsafekzg"
)

// =============================================================================
// Shared Witness Builders & Telemetry Types
// =============================================================================

type ecdsaTestTuple struct {
	Z, R, S *big.Int
	PK, RPt affinePt
}

func makeECDSATuple(cfg *CurveCfg, privSeed, nonceSeed, msgSeed int64) ecdsaTestTuple {
	gPt := affinePt{X: cfg.GX, Y: cfg.GY}
	dPriv := cfg.ModN(new(big.Int).Add(mustHex("123456789ABCDEF0112233445566778899AABBCCDDEEFF00112233445566"), big.NewInt(privSeed*9973)))
	kNonce := cfg.ModN(new(big.Int).Add(mustHex("FEDCBA9876543210AABBCCDDEEFF00112233445566778899001122334455"), big.NewInt(nonceSeed*7919)))
	zMsg := cfg.ModN(new(big.Int).Add(mustHex("00112233445566778899AABBCCDDEEFF0123456789ABCDEF0123456789AB"), big.NewInt(msgSeed*65537)))
	pk := cfg.EcMul(dPriv, gPt)
	rPt := cfg.EcMul(kNonce, gPt)
	r := cfg.ModN(rPt.X)
	kInv := new(big.Int).ModInverse(kNonce, cfg.N)
	s := cfg.ModN(new(big.Int).Mul(kInv, new(big.Int).Add(zMsg, new(big.Int).Mul(r, dPriv))))
	return ecdsaTestTuple{Z: zMsg, R: r, S: s, PK: pk, RPt: rPt}
}

func makeRealSecp256k1ECDSATuple(t *testing.T, msgStr string) ecdsaTestTuple {
	t.Helper()
	gPt := affinePt{X: Secp256k1Cfg.GX, Y: Secp256k1Cfg.GY}
	privKey, err := secp_ecdsa.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatalf("secp_ecdsa keygen: %v", err)
	}
	msgBytes := []byte(msgStr)
	sigBin, err := privKey.Sign(msgBytes, nil)
	if err != nil {
		t.Fatalf("secp_ecdsa sign: %v", err)
	}
	var parsedSig secp_ecdsa.Signature
	parsedSig.SetBytes(sigBin)
	rSig := new(big.Int).SetBytes(parsedSig.R[:32])
	sSig := new(big.Int).SetBytes(parsedSig.S[:32])
	zHash := secp_ecdsa.HashToInt(msgBytes)
	pkX, pkY := new(big.Int), new(big.Int)
	privKey.PublicKey.A.X.BigInt(pkX)
	privKey.PublicKey.A.Y.BigInt(pkY)
	pkPt := affinePt{X: pkX, Y: pkY}
	invS := new(big.Int).ModInverse(sSig, Secp256k1Cfg.N)
	rPt := Secp256k1Cfg.EcAdd(
		Secp256k1Cfg.EcMul(Secp256k1Cfg.ModN(new(big.Int).Mul(zHash, invS)), gPt),
		Secp256k1Cfg.EcMul(Secp256k1Cfg.ModN(new(big.Int).Mul(rSig, invS)), pkPt),
	)
	return ecdsaTestTuple{Z: zHash, R: rSig, S: sSig, PK: pkPt, RPt: rPt}
}

func buildMixed51Witness(cfg *CurveCfg, d *big.Int, qExp affinePt) (*MixedPi37Radix5NonzeroCircuit, *MixedPi37Radix5FullCircuit) {
	pts := cfg.DecomposeMixed51Leaves(d)
	wNZ := &MixedPi37Radix5NonzeroCircuit{Cfg: cfg}
	wFull := &MixedPi37Radix5FullCircuit{Cfg: cfg}
	if qExp.Inf {
		wNZ.QX, wNZ.QY = 0, 0
		wFull.QX, wFull.QY = 0, 0
	} else {
		wNZ.QX, wNZ.QY = qExp.X, qExp.Y
		wFull.QX, wFull.QY = qExp.X, qExp.Y
	}
	for j := 0; j < 51; j++ {
		wNZ.LeafX[j], wNZ.LeafY[j] = pts[j].X, pts[j].Y
		wFull.LeafX[j], wFull.LeafY[j] = pts[j].X, pts[j].Y
	}
	return wNZ, wFull
}

func buildOptVarBaseWitness(cfg *CurveCfg, kScalar *big.Int, pPt, qPt affinePt) (
	*OptSuperWindowedVarBaseCoreCircuit,
	*OptSuperWindowedVarBasePublicCircuit,
) {
	mask128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	kMod := cfg.ModN(kScalar)
	k0, k1 := big.NewInt(0), big.NewInt(0)
	for b := 0; b < 256; b++ {
		if kMod.Bit(b) == 1 {
			k0.Add(k0, cfg.VoronoiAlpha256[b])
			k1.Add(k1, cfg.VoronoiBeta256[b])
		}
	}
	s0, s1, c0, c1 := EisensteinDivVoronoi(k0, k1, cfg.FrobAN, cfg.FrobBN)
	p0, par0 := SignedOddPack(c0, 128)
	p1, par1 := SignedOddPack(c1, 128)

	var bPts [44]affinePt
	curP := pPt
	for s := 0; s < 22; s++ {
		if s > 0 {
			curP = cfg.EcAdd(curP, curP)
		}
		bPts[2*s] = curP
		bPts[2*s+1] = affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, curP.X)), Y: curP.Y}
	}

	for t := 0; t < 4; t++ {
		var acc [7]affinePt
		acc[6] = cfg.BlindBase4[t]
		var uAll, vAll [6][]*big.Int
		okAll := true
		for m := 5; m >= 0; m-- {
			wM := varBaseWinSizes[m]
			offM := varBaseWinOffsets[m]
			var tPt affinePt
			if m == 5 {
				tPt = cfg.BlindPow21_4[t]
			} else {
				tPt = cfg.EcDoublePow(acc[m+1], wM-1)
			}
			dPts := make([]affinePt, 2*wM)
			for s := 0; s < wM; s++ {
				bitIdx := offM + s
				y0 := bPts[2*s].Y
				if p0.Bit(bitIdx) == 0 {
					y0 = cfg.ModQ(new(big.Int).Neg(y0))
				}
				dPts[2*s] = affinePt{X: bPts[2*s].X, Y: y0}

				y1 := bPts[2*s+1].Y
				if p1.Bit(bitIdx) == 0 {
					y1 = cfg.ModQ(new(big.Int).Neg(y1))
				}
				dPts[2*s+1] = affinePt{X: bPts[2*s+1].X, Y: y1}
			}
			var ok bool
			acc[m], uAll[m], vAll[m], ok = cfg.BuildWindowDivisorWitness(tPt, dPts)
			if !ok {
				okAll = false
				break
			}
		}
		if !okAll {
			continue
		}
		topPt := cfg.BlindPow128_4[t]
		if topPt.X.Cmp(qPt.X) == 0 {
			continue
		}
		r1 := cfg.EcAdd(topPt, qPt)
		if r1.Inf || r1.X.Cmp(bPts[0].X) == 0 {
			continue
		}
		rAfter0 := r1
		if par0 == 1 {
			rAfter0 = cfg.EcAdd(r1, cfg.EcNeg(bPts[0]))
		}
		if rAfter0.Inf || rAfter0.X.Cmp(bPts[1].X) == 0 {
			continue
		}

		wCore := &OptSuperWindowedVarBaseCoreCircuit{
			Cfg:     cfg,
			QX:      qPt.X, QY: qPt.Y,
			PX:      pPt.X, PY: pPt.Y,
			CPacked: [2]frontend.Variable{p0, p1},
			CPar:    [2]frontend.Variable{par0, par1},
			BlindB0: t & 1,
			BlindB1: (t >> 1) & 1,
		}
		wPub := &OptSuperWindowedVarBasePublicCircuit{
			Cfg:     cfg,
			QX:      qPt.X, QY: qPt.Y,
			PX:      pPt.X, PY: pPt.Y,
			KLo128:  new(big.Int).And(kMod, mask128),
			KHi128:  new(big.Int).Rsh(kMod, 128),
			CPacked: [2]frontend.Variable{p0, p1},
			CPar:    [2]frontend.Variable{par0, par1},
			S0:      cfg.ModQ(s0),
			S1:      cfg.ModQ(s1),
			BlindB0: t & 1,
			BlindB1: (t >> 1) & 1,
		}
		for m := 0; m < 6; m++ {
			wCore.AX[m], wCore.AY[m] = acc[m].X, acc[m].Y
			wPub.AX[m], wPub.AY[m] = acc[m].X, acc[m].Y
			if m < 4 {
				for k := 0; k < 23; k++ {
					wCore.U0_3[m][k] = uAll[m][k]
					wPub.U0_3[m][k] = uAll[m][k]
				}
				for k := 0; k < 21; k++ {
					wCore.V0_3[m][k] = vAll[m][k]
					wPub.V0_3[m][k] = vAll[m][k]
				}
			} else {
				for k := 0; k < 24; k++ {
					wCore.U4_5[m-4][k] = uAll[m][k]
					wPub.U4_5[m-4][k] = uAll[m][k]
				}
				for k := 0; k < 22; k++ {
					wCore.V4_5[m-4][k] = vAll[m][k]
					wPub.V4_5[m-4][k] = vAll[m][k]
				}
			}
		}
		return wCore, wPub
	}
	panic("buildOptVarBaseWitness: all 4 blinders collided")
}

func buildOptZeroCommitterELMWitness(cfg *CurveCfg, kScalar *big.Int, pPt, qPt affinePt) *OptZeroCommitterELMVarBaseCircuit {
	mask128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	kMod := cfg.ModN(kScalar)
	u0, u1, v0, v1 := cfg.FindShort4DAmicableVector(kMod)

	k0, k1 := big.NewInt(0), big.NewInt(0)
	for b := 0; b < 256; b++ {
		if kMod.Bit(b) == 1 {
			k0.Add(k0, cfg.VoronoiAlpha256[b])
			k1.Add(k1, cfg.VoronoiBeta256[b])
		}
	}
	kv0 := new(big.Int).Sub(new(big.Int).Mul(k0, v0), new(big.Int).Mul(k1, v1))
	kv1 := new(big.Int).Sub(new(big.Int).Add(new(big.Int).Mul(k0, v1), new(big.Int).Mul(k1, v0)), new(big.Int).Mul(k1, v1))
	s0, s1, rem0, rem1 := EisensteinDivVoronoi(new(big.Int).Add(kv0, u0), new(big.Int).Add(kv1, u1), cfg.FrobAN, cfg.FrobBN)
	if rem0.Sign() != 0 || rem1.Sign() != 0 {
		panic("4D amicable remainder non-zero")
	}

	const L = 65
	uP0, uPar0 := SignedOddPack(u0, L)
	uP1, uPar1 := SignedOddPack(u1, L)
	vP0, vPar0 := SignedOddPack(v0, L)
	vP1, vPar1 := SignedOddPack(v1, L)

	return &OptZeroCommitterELMVarBaseCircuit{
		Cfg:     cfg,
		KLo128:  new(big.Int).And(kMod, mask128),
		KHi128:  new(big.Int).Rsh(kMod, 128),
		PX:      pPt.X, PY: pPt.Y,
		QX:      qPt.X, QY: qPt.Y,
		UPacked: [2]frontend.Variable{uP0, uP1},
		UPar:    [2]frontend.Variable{uPar0, uPar1},
		VPacked: [2]frontend.Variable{vP0, vP1},
		VPar:    [2]frontend.Variable{vPar0, vPar1},
		S0:      cfg.ModQ(s0),
		S1:      cfg.ModQ(s1),
		BlindB0: 0,
		BlindB1: 0,
	}
}

func buildOptMinkowski6DECDSAWitness(cfg *CurveCfg, tup ecdsaTestTuple) (
	*OptMinkowski6DECDSACoreCircuit,
	*OptMinkowski6DECDSAPublicCircuit,
) {
	const W = 11
	const LW = 8
	const L = 88

	mask128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	zMod, rMod, sMod := cfg.ModN(tup.Z), cfg.ModN(tup.R), cfg.ModN(tup.S)
	vec6 := cfg.FindShort6DECDSAVector(zMod, rMod, sMod)

	fold := func(v *big.Int) (*big.Int, *big.Int) {
		f0, f1 := big.NewInt(0), big.NewInt(0)
		for i := 0; i < 256; i++ {
			if v.Bit(i) == 1 {
				f0.Add(f0, cfg.VoronoiAlpha256[i])
				f1.Add(f1, cfg.VoronoiBeta256[i])
			}
		}
		return f0, f1
	}
	eisMul := func(x0, x1, y0, y1 *big.Int) (*big.Int, *big.Int) {
		xy1 := new(big.Int).Mul(x1, y1)
		return new(big.Int).Sub(new(big.Int).Mul(x0, y0), xy1),
			new(big.Int).Sub(new(big.Int).Add(new(big.Int).Mul(x0, y1), new(big.Int).Mul(x1, y0)), xy1)
	}

	z0, z1 := fold(zMod)
	r0, r1 := fold(rMod)
	s0F, s1F := fold(sMod)

	bs0, bs1 := eisMul(vec6[2], vec6[3], s0F, s1F)
	ar0, ar1 := eisMul(vec6[0], vec6[1], r0, r1)
	q1_0, q1_1, rem1_0, rem1_1 := EisensteinDivVoronoi(new(big.Int).Add(bs0, ar0), new(big.Int).Add(bs1, ar1), cfg.FrobAN, cfg.FrobBN)
	if rem1_0.Sign() != 0 || rem1_1.Sign() != 0 {
		panic("6D ECDSA bridge 1 non-zero")
	}

	cs0, cs1 := eisMul(vec6[4], vec6[5], s0F, s1F)
	az0, az1 := eisMul(vec6[0], vec6[1], z0, z1)
	q2_0, q2_1, rem2_0, rem2_1 := EisensteinDivVoronoi(new(big.Int).Add(cs0, az0), new(big.Int).Add(cs1, az1), cfg.FrobAN, cfg.FrobBN)
	if rem2_0.Sign() != 0 || rem2_1.Sign() != 0 {
		panic("6D ECDSA bridge 2 non-zero")
	}

	var packed [6]*big.Int
	var par [6]int64
	for j := 0; j < 6; j++ {
		packed[j], par[j] = SignedOddPack(vec6[j], L)
	}

	var rPts, qPts [22]affinePt
	curR, curQ := tup.RPt, tup.PK
	for sv := 0; sv < W; sv++ {
		if sv > 0 {
			curR = cfg.EcAdd(curR, curR)
			curQ = cfg.EcAdd(curQ, curQ)
		}
		rPts[2*sv], rPts[2*sv+1] = curR, affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, curR.X)), Y: curR.Y}
		qPts[2*sv], qPts[2*sv+1] = curQ, affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, curQ.X)), Y: curQ.Y}
	}

	rOvf := int64(0)
	rGap := big.NewInt(0)
	if cfg.Q.Cmp(cfg.N) > 0 && tup.RPt.X.Cmp(cfg.N) >= 0 {
		rOvf = 1
		rGap = new(big.Int).Sub(new(big.Int).Sub(cfg.Q, big.NewInt(1)), tup.RPt.X)
	}

	for t := 0; t < 4; t++ {
		var acc [LW + 1]affinePt
		acc[LW] = cfg.BlindBase4[t]
		var uAll, vAll [LW][]*big.Int
		okAll := true

		for m := LW - 1; m >= 0; m-- {
			var tPt affinePt
			if m == LW-1 {
				tPt = cfg.BlindPow10_4[t]
			} else {
				tPt = cfg.EcDoublePow(acc[m+1], W-1)
			}
			dPts := make([]affinePt, 6*W)
			for sv := 0; sv < W; sv++ {
				bIdx := W*m + sv
				for rIdx := 0; rIdx < 2; rIdx++ {
					yR := rPts[2*sv+rIdx].Y
					if packed[rIdx].Bit(bIdx) == 0 {
						yR = cfg.ModQ(new(big.Int).Neg(yR))
					}
					dPts[6*sv+rIdx] = affinePt{X: rPts[2*sv+rIdx].X, Y: yR}

					yQ := qPts[2*sv+rIdx].Y
					if packed[2+rIdx].Bit(bIdx) == 0 {
						yQ = cfg.ModQ(new(big.Int).Neg(yQ))
					}
					dPts[6*sv+2+rIdx] = affinePt{X: qPts[2*sv+rIdx].X, Y: yQ}

					yG := cfg.FixedGPow11[2*sv+rIdx].Y
					if packed[4+rIdx].Bit(bIdx) == 0 {
						yG = cfg.ModQ(new(big.Int).Neg(yG))
					}
					dPts[6*sv+4+rIdx] = affinePt{X: cfg.FixedGPow11[2*sv+rIdx].X, Y: yG}
				}
			}
			var ok bool
			acc[m], uAll[m], vAll[m], ok = cfg.BuildWindowDivisorWitness(tPt, dPts)
			if !ok {
				okAll = false
				break
			}
		}
		if !okAll {
			continue
		}

		wCore := &OptMinkowski6DECDSACoreCircuit{
			Cfg:     cfg,
			PKX:     tup.PK.X, PKY: tup.PK.Y,
			RX:      tup.RPt.X, RY: tup.RPt.Y,
			ROvfBit: rOvf,
			RGap129: rGap,
			Q1_0:    cfg.ModQ(q1_0), Q1_1: cfg.ModQ(q1_1),
			Q2_0:    cfg.ModQ(q2_0), Q2_1: cfg.ModQ(q2_1),
			BlindB0: t & 1,
			BlindB1: (t >> 1) & 1,
		}
		wPub := &OptMinkowski6DECDSAPublicCircuit{
			Cfg:     cfg,
			ZLo128:  new(big.Int).And(zMod, mask128), ZHi128: new(big.Int).Rsh(zMod, 128),
			RLo128:  new(big.Int).And(rMod, mask128), RHi128: new(big.Int).Rsh(rMod, 128),
			SLo128:  new(big.Int).And(sMod, mask128), SHi128: new(big.Int).Rsh(sMod, 128),
			PKX:     tup.PK.X, PKY: tup.PK.Y,
			RX:      tup.RPt.X, RY: tup.RPt.Y,
			ROvfBit: rOvf,
			RGap129: rGap,
			Q1_0:    cfg.ModQ(q1_0), Q1_1: cfg.ModQ(q1_1),
			Q2_0:    cfg.ModQ(q2_0), Q2_1: cfg.ModQ(q2_1),
			BlindB0: t & 1,
			BlindB1: (t >> 1) & 1,
		}
		for i := 0; i < 256; i++ {
			wCore.ZBits[i] = zMod.Bit(i)
			wCore.RBits[i] = rMod.Bit(i)
			wCore.SBits[i] = sMod.Bit(i)
		}
		for j := 0; j < 6; j++ {
			wCore.CPacked[j], wCore.CPar[j] = packed[j], par[j]
			wPub.CPacked[j], wPub.CPar[j] = packed[j], par[j]
		}
		for m := 0; m < LW; m++ {
			wCore.AX[m], wCore.AY[m] = acc[m].X, acc[m].Y
			wPub.AX[m], wPub.AY[m] = acc[m].X, acc[m].Y
			for k := 0; k < 35; k++ {
				wCore.U[m][k] = uAll[m][k]
				wPub.U[m][k] = uAll[m][k]
			}
			for k := 0; k < 33; k++ {
				wCore.V[m][k] = vAll[m][k]
				wPub.V[m][k] = vAll[m][k]
			}
		}
		return wCore, wPub
	}
	panic("buildOptMinkowski6DECDSAWitness: all 4 blinders collided")
}

func buildOptBatchECDSAWitness(cfg *CurveCfg, tuples []ecdsaTestTuple) *OptBatchECDSACircuit {
	M := len(tuples)
	w := NewEmptyOptBatchECDSACircuit(cfg, M)
	mask128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	for m := 0; m < M; m++ {
		t := tuples[m]
		w.ZLo128[m] = new(big.Int).And(t.Z, mask128)
		w.ZHi128[m] = new(big.Int).Rsh(t.Z, 128)
		w.RLo128[m] = new(big.Int).And(t.R, mask128)
		w.RHi128[m] = new(big.Int).Rsh(t.R, 128)
		w.SLo128[m] = new(big.Int).And(t.S, mask128)
		w.SHi128[m] = new(big.Int).Rsh(t.S, 128)
		w.PKX[m], w.PKY[m] = t.PK.X, t.PK.Y
		w.RX[m], w.RY[m] = t.RPt.X, t.RPt.Y
		if cfg.Q.Cmp(cfg.N) > 0 && t.RPt.X.Cmp(cfg.N) >= 0 {
			w.ROvfBit[m] = 1
			w.RGap129[m] = new(big.Int).Sub(new(big.Int).Sub(cfg.Q, big.NewInt(1)), t.RPt.X)
		} else {
			w.ROvfBit[m] = 0
			w.RGap129[m] = 0
		}
	}
	return w
}

func pedersenCommitVec(cfg *CurveCfg, vec []*big.Int, basis []affinePt) affinePt {
	acc := affinePt{Inf: true}
	for i, v := range vec {
		vm := cfg.ModN(v)
		if vm.Sign() != 0 {
			acc = cfg.EcAdd(acc, cfg.EcMul(vm, basis[i]))
		}
	}
	return acc
}

func deriveFoldChallenge(cfg *CurveCfg, w1, e1 affinePt, u1, x1 *big.Int, w2, tPt affinePt, x2 *big.Int) (*big.Int, int64, *big.Int) {
	h := cfg.MiMC7SpongeOff(w1.X, w1.Y, e1.X, e1.Y, u1, x1, w2.X, w2.Y, tPt.X, tPt.Y, x2)
	mask128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	rPacked := new(big.Int).And(h, mask128)
	rPar := int64(h.Bit(128))
	rSigned := new(big.Int).Add(new(big.Int).Sub(new(big.Int).Mul(big.NewInt(2), rPacked), mask128), big.NewInt(rPar))
	return rPacked, rPar, rSigned
}

// =============================================================================
// Benchmark Telemetry Structs
// =============================================================================

type BackendBenchRow struct {
	Name        string  `json:"name"`
	Backend     string  `json:"backend"` // "groth16" or "plonk_kzg"
	Curve       string  `json:"curve"`
	Constraints int     `json:"constraints"`
	CompileMs   float64 `json:"compile_ms"`
	SRSMs       float64 `json:"srs_ms"`
	SetupMs     float64 `json:"setup_ms"`
	ProveMs     float64 `json:"prove_ms"`
	VerifyMs    float64 `json:"verify_ms"`
	ProofBytes  int     `json:"proof_bytes"`
	PeakAllocMB float64 `json:"peak_alloc_mb"`
	Verified    bool    `json:"verified"`
}

type IVCChainBenchRow struct {
	K                     int             `json:"k_signatures"`
	PrimaryF1R1CS         int             `json:"primary_f1_r1cs"`
	PrimaryF1SCS          int             `json:"primary_f1_scs"`
	SecondaryF2R1CS       int             `json:"secondary_f2_r1cs"`
	SecondaryF2SCS        int             `json:"secondary_f2_scs"`
	FoldOnlyTotalMs       float64         `json:"fold_only_total_ms"`
	FoldOnlyMsPerSig      float64         `json:"fold_only_ms_per_sig"`
	FullStepSolveTotalMs  float64         `json:"full_step_solve_total_ms"`
	FullStepSolveMsPerSig float64         `json:"full_step_solve_ms_per_sig"`
	DeciderGroth16        BackendBenchRow `json:"decider_groth16"`
	DeciderPlonkKZG       BackendBenchRow `json:"decider_plonk_kzg"`
	AllStepsVerified      bool            `json:"all_steps_verified"`
}

type Yol1GoReport struct {
	GnarkVersion         string             `json:"gnark_version"`
	GoVersion            string             `json:"go_version"`
	Arch                 string             `json:"arch"`
	NumCPU               int                `json:"num_cpu"`
	SecpR1CSCounts       map[string]int     `json:"secp256k1_r1cs_counts"`
	SecpSCSCounts        map[string]int     `json:"secp256k1_scs_counts"`
	Groth16Benchmarks    []BackendBenchRow  `json:"groth16_benchmarks"`
	PlonkKZGBenchmarks   []BackendBenchRow  `json:"plonk_kzg_benchmarks"`
	IVCBenchmarks        []IVCChainBenchRow `json:"ivc_benchmarks"`
	PlonkSoundnessChecks map[string]bool    `json:"plonk_soundness_checks"`
	IVCSoundnessChecks   map[string]bool    `json:"ivc_soundness_checks"`
}

func runBN254Groth16Bench(t *testing.T, name, curveLabel string, circuit, assignment frontend.Circuit) BackendBenchRow {
	t.Helper()
	runtime.GC()
	var mBefore runtime.MemStats
	runtime.ReadMemStats(&mBefore)

	t0 := time.Now()
	ccs, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, circuit)
	if err != nil {
		t.Fatalf("groth16 compile %s: %v", name, err)
	}
	compileMs := float64(time.Since(t0).Microseconds()) / 1000.0

	t1 := time.Now()
	pk, vk, err := groth16.Setup(ccs)
	if err != nil {
		t.Fatalf("groth16 setup %s: %v", name, err)
	}
	setupMs := float64(time.Since(t1).Microseconds()) / 1000.0

	fullWit, err := frontend.NewWitness(assignment, ecc.BN254.ScalarField())
	if err != nil {
		t.Fatalf("groth16 fullWitness %s: %v", name, err)
	}
	pubWit, err := fullWit.Public()
	if err != nil {
		t.Fatalf("groth16 pubWitness %s: %v", name, err)
	}

	t2 := time.Now()
	proof, err := groth16.Prove(ccs, pk, fullWit)
	if err != nil {
		t.Fatalf("groth16 prove %s: %v", name, err)
	}
	proveMs := float64(time.Since(t2).Microseconds()) / 1000.0

	t3 := time.Now()
	err = groth16.Verify(proof, vk, pubWit)
	verifyMs := float64(time.Since(t3).Microseconds()) / 1000.0
	if err != nil {
		t.Fatalf("groth16 verify %s failed: %v", name, err)
	}

	var buf bytes.Buffer
	if _, err := proof.WriteTo(&buf); err != nil {
		t.Fatalf("groth16 proof serialize %s: %v", name, err)
	}

	var mAfter runtime.MemStats
	runtime.ReadMemStats(&mAfter)
	allocMB := float64(mAfter.TotalAlloc-mBefore.TotalAlloc) / (1024.0 * 1024.0)

	fmt.Printf("[GROTH16  BN254] %-32s | %8d R1CS | Cmp %6.1fms | Set %7.1fms | Prv %8.1fms | Ver %5.2fms | %4d B | %6.1f MB\n",
		name, ccs.GetNbConstraints(), compileMs, setupMs, proveMs, verifyMs, buf.Len(), allocMB)

	return BackendBenchRow{
		Name:        name,
		Backend:     "groth16",
		Curve:       curveLabel,
		Constraints: ccs.GetNbConstraints(),
		CompileMs:   compileMs,
		SRSMs:       0,
		SetupMs:     setupMs,
		ProveMs:     proveMs,
		VerifyMs:    verifyMs,
		ProofBytes:  buf.Len(),
		PeakAllocMB: allocMB,
		Verified:    true,
	}
}

func runBN254PlonkKZGBench(t *testing.T, name, curveLabel string, circuit, assignment frontend.Circuit) BackendBenchRow {
	t.Helper()
	runtime.GC()
	var mBefore runtime.MemStats
	runtime.ReadMemStats(&mBefore)

	t0 := time.Now()
	ccs, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, circuit)
	if err != nil {
		t.Fatalf("plonk compile %s: %v", name, err)
	}
	compileMs := float64(time.Since(t0).Microseconds()) / 1000.0

	tSrs := time.Now()
	srs, srsLagrange, err := unsafekzg.NewSRS(ccs)
	if err != nil {
		t.Fatalf("plonk NewSRS %s: %v", name, err)
	}
	srsMs := float64(time.Since(tSrs).Microseconds()) / 1000.0

	t1 := time.Now()
	pk, vk, err := plonk.Setup(ccs, srs, srsLagrange)
	if err != nil {
		t.Fatalf("plonk setup %s: %v", name, err)
	}
	setupMs := float64(time.Since(t1).Microseconds()) / 1000.0

	fullWit, err := frontend.NewWitness(assignment, ecc.BN254.ScalarField())
	if err != nil {
		t.Fatalf("plonk fullWitness %s: %v", name, err)
	}
	pubWit, err := fullWit.Public()
	if err != nil {
		t.Fatalf("plonk pubWitness %s: %v", name, err)
	}

	t2 := time.Now()
	proof, err := plonk.Prove(ccs, pk, fullWit)
	if err != nil {
		t.Fatalf("plonk prove %s: %v", name, err)
	}
	proveMs := float64(time.Since(t2).Microseconds()) / 1000.0

	t3 := time.Now()
	err = plonk.Verify(proof, vk, pubWit)
	verifyMs := float64(time.Since(t3).Microseconds()) / 1000.0
	if err != nil {
		t.Fatalf("plonk verify %s failed: %v", name, err)
	}

	var buf bytes.Buffer
	if _, err := proof.WriteTo(&buf); err != nil {
		t.Fatalf("plonk proof serialize %s: %v", name, err)
	}

	var mAfter runtime.MemStats
	runtime.ReadMemStats(&mAfter)
	allocMB := float64(mAfter.TotalAlloc-mBefore.TotalAlloc) / (1024.0 * 1024.0)

	fmt.Printf("[PLONK-KZG BN254] %-31s | %8d SCS  | Cmp %6.1fms | SRS %6.1fms | Set %7.1fms | Prv %8.1fms | Ver %5.2fms | %4d B | %6.1f MB\n",
		name, ccs.GetNbConstraints(), compileMs, srsMs, setupMs, proveMs, verifyMs, buf.Len(), allocMB)

	return BackendBenchRow{
		Name:        name,
		Backend:     "plonk_kzg",
		Curve:       curveLabel,
		Constraints: ccs.GetNbConstraints(),
		CompileMs:   compileMs,
		SRSMs:       srsMs,
		SetupMs:     setupMs,
		ProveMs:     proveMs,
		VerifyMs:    verifyMs,
		ProofBytes:  buf.Len(),
		PeakAllocMB: allocMB,
		Verified:    true,
	}
}

func makeOfficialECDSAWork(t *testing.T, M int) (*OfficialEmulatedBatchECDSACircuit, *OfficialEmulatedBatchECDSACircuit) {
	t.Helper()
	wOff := NewEmptyOfficialBatchECDSACircuit(M)
	for m := 0; m < M; m++ {
		priv, err := secp_ecdsa.GenerateKey(rand.Reader)
		if err != nil {
			t.Fatalf("keygen: %v", err)
		}
		msg := []byte(fmt.Sprintf("yol1-official-plonk-vs-groth16-%d", m))
		sigBin, err := priv.Sign(msg, nil)
		if err != nil {
			t.Fatalf("sign: %v", err)
		}
		var ps secp_ecdsa.Signature
		ps.SetBytes(sigBin)
		rBig := new(big.Int).SetBytes(ps.R[:32])
		sBig := new(big.Int).SetBytes(ps.S[:32])
		zBig := secp_ecdsa.HashToInt(msg)
		wOff.Sigs[m] = ecdsa.Signature[emulated.Secp256k1Fr]{
			R: emulated.ValueOf[emulated.Secp256k1Fr](rBig),
			S: emulated.ValueOf[emulated.Secp256k1Fr](sBig),
		}
		wOff.Msgs[m] = emulated.ValueOf[emulated.Secp256k1Fr](zBig)
		wOff.Pubs[m] = ecdsa.PublicKey[emulated.Secp256k1Fp, emulated.Secp256k1Fr]{
			X: emulated.ValueOf[emulated.Secp256k1Fp](priv.PublicKey.A.X),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](priv.PublicKey.A.Y),
		}
	}
	return NewEmptyOfficialBatchECDSACircuit(M), wOff
}

// =============================================================================
// Helper: Run Real K-Signature secp256k1 <-> secq256k1 Nova IVC Chain + Decider
// =============================================================================

type ivcFinalAccumulator struct {
	K            int
	StateFinalP  *big.Int
	StateFinalN  *big.Int
	ZAccN        [8]*big.Int
	EAccN        [4]*big.Int
	UAccN        *big.Int
	WFinalSecp   affinePt
	EFinalSecp   affinePt
	BasisSecp    []affinePt
	ZAccP        [9]*big.Int
	EAccP        [6]*big.Int
	UAccP        *big.Int
	WFinalSecq   affinePt
	EFinalSecq   affinePt
	FoldOnlyMs   float64
	FullSolveMs  float64
	FailedAtStep int // 0 if all passed
	FailReason   string
}

func runRealSecpSecqNovaIVCChain(
	t *testing.T,
	tuples []ecdsaTestTuple,
	corruptStep1Based int, // 0 = honest; e.g. 37 = corrupt 37th signature!
	corruptMode string,    // "sig_s_plus_1" or "msg_z_plus_1"
) ivcFinalAccumulator {
	t.Helper()
	InitHat1Tables()
	K := len(tuples)
	pField := ecc.SECP256K1.BaseField()
	nField := ecc.SECP256K1.ScalarField()
	mask128 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))

	makePedersenBasis := func(cfg *CurveCfg, count int) []affinePt {
		g := affinePt{X: cfg.GX, Y: cfg.GY}
		out := make([]affinePt, count)
		for i := 0; i < count; i++ {
			out[i] = cfg.EcMul(big.NewInt(int64(10007*(i+1)+37)), g)
		}
		return out
	}
	basisSecp := makePedersenBasis(Secp256k1Cfg, 8)
	basisSecq := makePedersenBasis(Secq256k1Cfg, 9)

	// Initialize non-zero Relaxed R1CS accumulators on BOTH sides by folding 2 bootstrap signatures
	boot0 := makeRealSecp256k1ECDSATuple(t, "ivc-bootstrap-0")
	boot1 := makeRealSecp256k1ECDSATuple(t, "ivc-bootstrap-1")

	zAccN, err := makeECDSAScalarStrictWitness(Secp256k1Cfg.N, boot0.R, boot0.S, boot0.Z)
	if err != nil {
		t.Fatalf("boot0 N: %v", err)
	}
	zBoot1N, err := makeECDSAScalarStrictWitness(Secp256k1Cfg.N, boot1.R, boot1.S, boot1.Z)
	if err != nil {
		t.Fatalf("boot1 N: %v", err)
	}
	r0 := big.NewInt(3)
	tInitN := computeECDSAScalarCrossTerm(Secp256k1Cfg.N, zAccN, zBoot1N, big.NewInt(1), big.NewInt(1))
	for i := 0; i < 8; i++ {
		zAccN[i] = Secp256k1Cfg.ModN(new(big.Int).Add(zAccN[i], new(big.Int).Mul(r0, zBoot1N[i])))
	}
	uAccN := Secp256k1Cfg.ModN(new(big.Int).Add(big.NewInt(1), r0))
	var eAccN [4]*big.Int
	for i := 0; i < 4; i++ {
		eAccN[i] = Secp256k1Cfg.ModN(new(big.Int).Mul(r0, tInitN[i]))
	}
	if !verifyECDSAScalarRelaxedR1CS(Secp256k1Cfg.N, zAccN, uAccN, eAccN) {
		t.Fatalf("bootstrap N relaxed R1CS failed")
	}

	zAccP := makeCurvePtStrictWitness(Secp256k1Cfg.Q, boot0.RPt, boot0.PK)
	zBoot1P := makeCurvePtStrictWitness(Secp256k1Cfg.Q, boot1.RPt, boot1.PK)
	tInitP := computeCurvePtCrossTerm(Secp256k1Cfg.Q, zAccP, zBoot1P, big.NewInt(1), big.NewInt(1))
	for i := 0; i < 9; i++ {
		zAccP[i] = Secp256k1Cfg.ModQ(new(big.Int).Add(zAccP[i], new(big.Int).Mul(r0, zBoot1P[i])))
	}
	uAccP := Secp256k1Cfg.ModQ(new(big.Int).Add(big.NewInt(1), r0))
	var eAccP [6]*big.Int
	for i := 0; i < 6; i++ {
		eAccP[i] = Secp256k1Cfg.ModQ(new(big.Int).Mul(r0, tInitP[i]))
	}
	if !verifyCurvePtRelaxedR1CS(Secp256k1Cfg.Q, zAccP, uAccP, eAccP) {
		t.Fatalf("bootstrap P relaxed R1CS failed")
	}

	w1Secp := pedersenCommitVec(Secp256k1Cfg, zAccN[:], basisSecp)
	e1Secp := pedersenCommitVec(Secp256k1Cfg, eAccN[:], basisSecp[:4])
	w1Secq := pedersenCommitVec(Secq256k1Cfg, zAccP[:], basisSecq)
	e1Secq := pedersenCommitVec(Secq256k1Cfg, eAccP[:], basisSecq[:6])

	stateP := big.NewInt(202601)
	stateN := big.NewInt(202602)

	var foldOnlyDur time.Duration
	var fullSolveDur time.Duration

	for stepIdx := 0; stepIdx < K; stepIdx++ {
		step1 := stepIdx + 1
		tup := tuples[stepIdx]

		// Honest witness from valid tuple; if corruptStep1Based == step1, tamper signature BEFORE verification!
		wF1PubOnly := func(tp ecdsaTestTuple) *OptMinkowski6DECDSAPublicCircuit {
			_, wp := buildOptMinkowski6DECDSAWitness(Secp256k1Cfg, tp)
			return wp
		}
		honestECDSA := wF1PubOnly(tup)

		// Apply adversarial tampering at step 37 if requested!
		tamperedTup := tup
		if corruptStep1Based == step1 {
			if corruptMode == "sig_s_plus_1" {
				tamperedTup.S = Secp256k1Cfg.ModN(new(big.Int).Add(tup.S, big.NewInt(1)))
			} else {
				tamperedTup.Z = Secp256k1Cfg.ModN(new(big.Int).Add(tup.Z, big.NewInt(1)))
			}
		}

		tFoldStart := time.Now()

		// ---------------------------------------------------------------------
		// Step A: Build fresh strict R1CS instances & compute cross-terms T
		// ---------------------------------------------------------------------
		// Note: For corrupted step, keep honest u1, u2 in Z2 so strict R1CS detects s' != s!
		zFreshN, err := makeECDSAScalarStrictWitness(Secp256k1Cfg.N, tup.R, tup.S, tup.Z)
		if err != nil {
			return ivcFinalAccumulator{K: K, FailedAtStep: step1, FailReason: err.Error()}
		}
		if corruptStep1Based == step1 {
			zFreshN[2] = tamperedTup.S
			zFreshN[3] = tamperedTup.Z
			// Check strict R1CS on F_n immediately — forged signature violates u1*s=z or u2*s=r!
			if verifyECDSAScalarRelaxedR1CS(Secp256k1Cfg.N, zFreshN, big.NewInt(1), [4]*big.Int{big.NewInt(0), big.NewInt(0), big.NewInt(0), big.NewInt(0)}) {
				t.Fatalf("forged signature at step %d unexpectedly satisfied strict F_n R1CS!", step1)
			}
		}
		tVecN := computeECDSAScalarCrossTerm(Secp256k1Cfg.N, zAccN, zFreshN, uAccN, big.NewInt(1))

		w2Secp := pedersenCommitVec(Secp256k1Cfg, zFreshN[:], basisSecp)
		tSecp := pedersenCommitVec(Secp256k1Cfg, tVecN[:], basisSecp[:4])
		rPackP, rParP, rSignedP := deriveFoldChallenge(Secp256k1Cfg, w1Secp, e1Secp, uAccN, zAccN[1], w2Secp, tSecp, zFreshN[1])
		rModNP := Secp256k1Cfg.ModN(rSignedP)
		rModPP := Secp256k1Cfg.ModQ(rSignedP)

		var zNextN [8]*big.Int
		for i := 0; i < 8; i++ {
			zNextN[i] = Secp256k1Cfg.ModN(new(big.Int).Add(zAccN[i], new(big.Int).Mul(rModNP, zFreshN[i])))
		}
		var eNextN [4]*big.Int
		for i := 0; i < 4; i++ {
			eNextN[i] = Secp256k1Cfg.ModN(new(big.Int).Add(eAccN[i], new(big.Int).Mul(rModNP, tVecN[i])))
		}
		uNextN := Secp256k1Cfg.ModN(new(big.Int).Add(uAccN, rModNP))
		wNextSecp := Secp256k1Cfg.EcAdd(w1Secp, Secp256k1Cfg.EcMul(rModNP, w2Secp))
		eNextSecp := Secp256k1Cfg.EcAdd(e1Secp, Secp256k1Cfg.EcMul(rModNP, tSecp))

		// Secondary side (F_2 on F_n folding F_1 curve-point witnesses over F_p committed on secq256k1!)
		zFreshP := makeCurvePtStrictWitness(Secp256k1Cfg.Q, tup.RPt, tup.PK)
		tVecP := computeCurvePtCrossTerm(Secp256k1Cfg.Q, zAccP, zFreshP, uAccP, big.NewInt(1))
		w2Secq := pedersenCommitVec(Secq256k1Cfg, zFreshP[:], basisSecq)
		tSecq := pedersenCommitVec(Secq256k1Cfg, tVecP[:], basisSecq[:6])
		rPackN, rParN, rSignedN := deriveFoldChallenge(Secq256k1Cfg, w1Secq, e1Secq, uAccP, zAccP[1], w2Secq, tSecq, zFreshP[1])
		rModPN := Secq256k1Cfg.ModN(rSignedN) // secq256k1 group order = p!
		rModNN := Secq256k1Cfg.ModQ(rSignedN) // secq256k1 base field = n!

		var zNextP [9]*big.Int
		for i := 0; i < 9; i++ {
			zNextP[i] = Secq256k1Cfg.ModN(new(big.Int).Add(zAccP[i], new(big.Int).Mul(rModPN, zFreshP[i])))
		}
		var eNextP [6]*big.Int
		for i := 0; i < 6; i++ {
			eNextP[i] = Secq256k1Cfg.ModN(new(big.Int).Add(eAccP[i], new(big.Int).Mul(rModPN, tVecP[i])))
		}
		uNextP := Secq256k1Cfg.ModN(new(big.Int).Add(uAccP, rModPN))
		wNextSecq := Secq256k1Cfg.EcAdd(w1Secq, Secq256k1Cfg.EcMul(rModPN, w2Secq))
		eNextSecq := Secq256k1Cfg.EcAdd(e1Secq, Secq256k1Cfg.EcMul(rModPN, tSecq))

		foldOnlyDur += time.Since(tFoldStart)

		// Verify Relaxed R1CS Matrix Invariant on F_n (detects forged sig immediately!)
		if !verifyECDSAScalarRelaxedR1CS(Secp256k1Cfg.N, zNextN, uNextN, eNextN) {
			return ivcFinalAccumulator{
				K: K, FailedAtStep: step1,
				FailReason: fmt.Sprintf("Relaxed R1CS invariant on F_n BROKEN at step %d (%s)", step1, corruptMode),
			}
		}
		if !verifyCurvePtRelaxedR1CS(Secp256k1Cfg.Q, zNextP, uNextP, eNextP) {
			return ivcFinalAccumulator{
				K: K, FailedAtStep: step1,
				FailReason: fmt.Sprintf("Relaxed R1CS invariant on F_p BROKEN at step %d", step1),
			}
		}

		// Verify Pedersen commitment homomorphism on BOTH curves!
		wCheckSecp := pedersenCommitVec(Secp256k1Cfg, zNextN[:], basisSecp)
		eCheckSecp := pedersenCommitVec(Secp256k1Cfg, eNextN[:], basisSecp[:4])
		if wNextSecp.X.Cmp(wCheckSecp.X) != 0 || eNextSecp.X.Cmp(eCheckSecp.X) != 0 {
			t.Fatalf("secp256k1 Pedersen homomorphism mismatch at step %d", step1)
		}
		wCheckSecq := pedersenCommitVec(Secq256k1Cfg, zNextP[:], basisSecq)
		eCheckSecq := pedersenCommitVec(Secq256k1Cfg, eNextP[:], basisSecq[:6])
		if wNextSecq.X.Cmp(wCheckSecq.X) != 0 || eNextSecq.X.Cmp(eCheckSecq.X) != 0 {
			t.Fatalf("secq256k1 Pedersen homomorphism mismatch at step %d", step1)
		}

		// ---------------------------------------------------------------------
		// Step B: Full R1CS Witness Verification on BOTH F_1 (F_p) and F_2 (F_n)
		// ---------------------------------------------------------------------
		tSolveStart := time.Now()

		zMod, rMod, sMod := Secp256k1Cfg.ModN(tamperedTup.Z), Secp256k1Cfg.ModN(tamperedTup.R), Secp256k1Cfg.ModN(tamperedTup.S)
		zLo, zHi := new(big.Int).And(zMod, mask128), new(big.Int).Rsh(zMod, 128)
		rLo, rHi := new(big.Int).And(rMod, mask128), new(big.Int).Rsh(rMod, 128)
		sLo, sHi := new(big.Int).And(sMod, mask128), new(big.Int).Rsh(sMod, 128)

		statePNext := Secp256k1Cfg.MiMC7SpongeOff(stateP, tup.PK.X, tup.PK.Y, tup.RPt.X, zLo, rLo, sLo)
		wF1 := &Secp256k1ECDSAIVCPrimaryStepCircuit{
			StateIn: stateP, StateOut: statePNext,
			ZLo128: zLo, ZHi128: zHi,
			RLo128: rLo, RHi128: rHi,
			SLo128: sLo, SHi128: sHi,
			PKX: tup.PK.X, PKY: tup.PK.Y,
			RX: honestECDSA.RX, RY: honestECDSA.RY,
			ROvfBit: honestECDSA.ROvfBit, RGap129: honestECDSA.RGap129,
			CPacked: honestECDSA.CPacked, CPar: honestECDSA.CPar,
			Q1_0: honestECDSA.Q1_0, Q1_1: honestECDSA.Q1_1,
			Q2_0: honestECDSA.Q2_0, Q2_1: honestECDSA.Q2_1,
			ECDSABlindB0: honestECDSA.BlindB0, ECDSABlindB1: honestECDSA.BlindB1,
			AX: honestECDSA.AX, AY: honestECDSA.AY,
			U: honestECDSA.U, V: honestECDSA.V,
			W1X: w1Secp.X, W1Y: w1Secp.Y,
			E1X: e1Secp.X, E1Y: e1Secp.Y,
			U1: uAccN, X1: zAccN[1],
			W2X: w2Secp.X, W2Y: w2Secp.Y,
			TX: tSecp.X, TY: tSecp.Y,
			X2: zFreshN[1],
			WNextX: wNextSecp.X, WNextY: wNextSecp.Y,
			ENextX: eNextSecp.X, ENextY: eNextSecp.Y,
			UNext:   Secp256k1Cfg.ModQ(new(big.Int).Add(uAccN, rModPP)),
			XNext:   Secp256k1Cfg.ModQ(new(big.Int).Add(zAccN[1], new(big.Int).Mul(rModPP, zFreshN[1]))),
			RPacked: rPackP, RPar: rParP,
			FoldBlindB0: 0, FoldBlindB1: 0,
		}
		if err := test.IsSolved(&Secp256k1ECDSAIVCPrimaryStepCircuit{}, wF1, pField); err != nil {
			return ivcFinalAccumulator{
				K: K, FailedAtStep: step1,
				FailReason: fmt.Sprintf("Primary F_1 circuit REJECTED step %d: %v", step1, err),
			}
		}

		// Secondary F_2 step verification on F_n
		stateNNext := Secq256k1Cfg.MiMC7SpongeOff(stateN, zMod, rMod, sMod, zFreshN[6], zFreshN[7])
		wF2 := &Secq256k1ECDSAIVCSecondaryStepCircuit{
			StateIn: stateN, StateOut: stateNNext,
			MsgZ: zMod, SigR: rMod, SigS: sMod,
			U1Scalar: zFreshN[6], U2Scalar: zFreshN[7],
			W1X: w1Secq.X, W1Y: w1Secq.Y,
			E1X: e1Secq.X, E1Y: e1Secq.Y,
			U1: uAccP, X1: zAccP[1],
			W2X: w2Secq.X, W2Y: w2Secq.Y,
			TX: tSecq.X, TY: tSecq.Y,
			X2: zFreshP[1],
			WNextX: wNextSecq.X, WNextY: wNextSecq.Y,
			ENextX: eNextSecq.X, ENextY: eNextSecq.Y,
			UNext:   Secq256k1Cfg.ModQ(new(big.Int).Add(uAccP, rModNN)),
			XNext:   Secq256k1Cfg.ModQ(new(big.Int).Add(zAccP[1], new(big.Int).Mul(rModNN, zFreshP[1]))),
			RPacked: rPackN, RPar: rParN,
			BlindB0: 0, BlindB1: 0,
		}
		if err := test.IsSolved(&Secq256k1ECDSAIVCSecondaryStepCircuit{}, wF2, nField); err != nil {
			return ivcFinalAccumulator{
				K: K, FailedAtStep: step1,
				FailReason: fmt.Sprintf("Secondary F_2 circuit REJECTED step %d: %v", step1, err),
			}
		}

		fullSolveDur += time.Since(tSolveStart)

		// Advance accumulators & state chain
		zAccN, eAccN, uAccN = zNextN, eNextN, uNextN
		w1Secp, e1Secp = wNextSecp, eNextSecp
		zAccP, eAccP, uAccP = zNextP, eNextP, uNextP
		w1Secq, e1Secq = wNextSecq, eNextSecq
		stateP, stateN = statePNext, stateNNext
	}

	return ivcFinalAccumulator{
		K:            K,
		StateFinalP:  stateP,
		StateFinalN:  stateN,
		ZAccN:        zAccN,
		EAccN:        eAccN,
		UAccN:        uAccN,
		WFinalSecp:   w1Secp,
		EFinalSecp:   e1Secp,
		BasisSecp:    basisSecp,
		ZAccP:        zAccP,
		EAccP:        eAccP,
		UAccP:        uAccP,
		WFinalSecq:   w1Secq,
		EFinalSecq:   e1Secq,
		FoldOnlyMs:   float64(foldOnlyDur.Microseconds()) / 1000.0,
		FullSolveMs:  float64(fullSolveDur.Microseconds()) / 1000.0,
		FailedAtStep: 0,
	}
}

func buildDeciderAssignment(acc ivcFinalAccumulator) *NovaIVCDeciderCircuit {
	bnR := ecc.BN254.ScalarField()
	modBN := func(v *big.Int) *big.Int {
		r := new(big.Int).Mod(v, bnR)
		if r.Sign() < 0 {
			r.Add(r, bnR)
		}
		return r
	}
	mask64 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
	stPLo := modBN(acc.StateFinalP)
	stNLo := modBN(acc.StateFinalN)
	wXLimb0 := new(big.Int).And(acc.WFinalSecp.X, mask64)
	eXLimb0 := new(big.Int).And(acc.EFinalSecp.X, mask64)

	// Compute native BN254 MiMC7 sponge matching mimc7SpongeCircuit
	bnCfg := &CurveCfg{Q: bnR}
	digest := bnCfg.MiMC7SpongeOff(big.NewInt(int64(acc.K)), stPLo, stNLo, wXLimb0, eXLimb0)

	w := &NovaIVCDeciderCircuit{
		NumSteps:      acc.K,
		StateFinalPLo: stPLo,
		StateFinalNLo: stNLo,
		DigestOut:     digest,
		UAccN:         emulated.ValueOf[emulated.Secp256k1Fr](acc.UAccN),
		UAccP:         emulated.ValueOf[emulated.Secp256k1Fp](acc.UAccP),
		WFinalSecp: sw_emulated.AffinePoint[emulated.Secp256k1Fp]{
			X: emulated.ValueOf[emulated.Secp256k1Fp](acc.WFinalSecp.X),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](acc.WFinalSecp.Y),
		},
		EFinalSecp: sw_emulated.AffinePoint[emulated.Secp256k1Fp]{
			X: emulated.ValueOf[emulated.Secp256k1Fp](acc.EFinalSecp.X),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](acc.EFinalSecp.Y),
		},
	}
	for j := 0; j < 4; j++ {
		w.PedersenBasisE[j] = sw_emulated.AffinePoint[emulated.Secp256k1Fp]{
			X: emulated.ValueOf[emulated.Secp256k1Fp](acc.BasisSecp[j].X),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](acc.BasisSecp[j].Y),
		}
		w.EAccN[j] = emulated.ValueOf[emulated.Secp256k1Fr](acc.EAccN[j])
	}
	for j := 0; j < 8; j++ {
		w.ZAccN[j] = emulated.ValueOf[emulated.Secp256k1Fr](acc.ZAccN[j])
	}
	for j := 0; j < 9; j++ {
		w.ZAccP[j] = emulated.ValueOf[emulated.Secp256k1Fp](acc.ZAccP[j])
	}
	for j := 0; j < 6; j++ {
		w.EAccP[j] = emulated.ValueOf[emulated.Secp256k1Fp](acc.EAccP[j])
	}
	return w
}

// =============================================================================
// MASTER TEST: Runs Deliverables 1 & 2 end-to-end and writes ../go_yol1_out.json
// =============================================================================

func TestYol1FullPlonkGroth16AndIVC64Suite(t *testing.T) {
	InitHat1Tables()
	bw6 := ecc.BW6_761.ScalarField()
	gGrump := affinePt{X: GrumpkinCfg.GX, Y: GrumpkinCfg.GY}

	// =========================================================================
	// PART 1: secp256k1 Native R1CS & SCS (Plonk) Exact Constraint Counts
	// =========================================================================
	secpR1CS := make(map[string]int)
	secpSCS := make(map[string]int)
	compileBoth := func(label string, f *big.Int, c frontend.Circuit) {
		csR, err := frontend.Compile(f, r1cs.NewBuilder, c)
		if err != nil {
			t.Fatalf("r1cs compile %s: %v", label, err)
		}
		csS, err := frontend.Compile(f, scs.NewBuilder, c)
		if err != nil {
			t.Fatalf("scs compile %s: %v", label, err)
		}
		secpR1CS[label] = csR.GetNbConstraints()
		secpSCS[label] = csS.GetNbConstraints()
		fmt.Printf("[SECP COUNTS] %-34s | R1CS: %8d | SCS (Plonk): %8d\n", label, csR.GetNbConstraints(), csS.GetNbConstraints())
	}

	compileBoth("fixed_mixed_pi37_radix5_nonzero", bw6, &MixedPi37Radix5NonzeroCircuit{Cfg: Secp256k1Cfg})
	compileBoth("fixed_mixed_pi37_radix5_full", bw6, &MixedPi37Radix5FullCircuit{Cfg: Secp256k1Cfg})
	compileBoth("varbase_opt_core", bw6, &OptSuperWindowedVarBaseCoreCircuit{Cfg: Secp256k1Cfg})
	compileBoth("varbase_opt_public_256bit", bw6, &OptSuperWindowedVarBasePublicCircuit{Cfg: Secp256k1Cfg})
	compileBoth("varbase_opt_zero_committer_elm", bw6, &OptZeroCommitterELMVarBaseCircuit{Cfg: Secp256k1Cfg})
	compileBoth("ecdsa_opt_6d_core", bw6, &OptMinkowski6DECDSACoreCircuit{Cfg: Secp256k1Cfg})
	compileBoth("ecdsa_opt_6d_public_256bit", bw6, &OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg})
	compileBoth("batch_ecdsa_opt_M4", bw6, NewEmptyOptBatchECDSACircuit(Secp256k1Cfg, 4))
	compileBoth("official_gnark_ecdsa_M1", ecc.BN254.ScalarField(), NewEmptyOfficialBatchECDSACircuit(1))
	compileBoth("official_gnark_ecdsa_M4", ecc.BN254.ScalarField(), NewEmptyOfficialBatchECDSACircuit(4))

	// Sanity check exact Hat 1 records preserved
	if secpR1CS["fixed_mixed_pi37_radix5_nonzero"] != 451 {
		t.Fatalf("expected 451 R1CS, got %d", secpR1CS["fixed_mixed_pi37_radix5_nonzero"])
	}
	if secpR1CS["varbase_opt_core"] != 1519 {
		t.Fatalf("expected 1519 R1CS, got %d", secpR1CS["varbase_opt_core"])
	}
	if secpR1CS["ecdsa_opt_6d_core"] != 2852 {
		t.Fatalf("expected 2852 R1CS, got %d", secpR1CS["ecdsa_opt_6d_core"])
	}

	// =========================================================================
	// PART 2: Real BN254 Groth16 vs Plonk (KZG) Apples-to-Apples Benchmarks
	// =========================================================================
	fmt.Println("==============================================================================================================================")
	fmt.Println("YOL 1 DELIVERABLE 1 — REAL GNARK v0.16.5 BN254 PLONK (KZG) vs GROTH16 WALL-CLOCK BENCHMARKS")
	fmt.Println("==============================================================================================================================")

	var grothRows []BackendBenchRow
	var plonkRows []BackendBenchRow

	benchPair := func(name, curveLabel string, circuit, assignment frontend.Circuit) {
		grothRows = append(grothRows, runBN254Groth16Bench(t, name, curveLabel, circuit, assignment))
		plonkRows = append(plonkRows, runBN254PlonkKZGBench(t, name, curveLabel, circuit, assignment))
	}

	// 1. Fixed-base 451 R1CS
	dFixed := mustHex("123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0")
	dFixed.Mod(dFixed, GrumpkinCfg.N)
	qFixed := GrumpkinCfg.EcMul(dFixed, gGrump)
	wMixNZ, _ := buildMixed51Witness(GrumpkinCfg, dFixed, qFixed)
	benchPair("fixed_mixed_pi37_radix5_nonzero", "BN254/Grumpkin(j=0)", &MixedPi37Radix5NonzeroCircuit{Cfg: GrumpkinCfg}, wMixNZ)

	// 2. VarBase Core (1,519 R1CS) & Zero-Committer ELM (1,987 R1CS)
	pVar := GrumpkinCfg.EcMul(big.NewInt(1337), gGrump)
	kVar := mustHex("210FEDCBA123456789ABCDEF09876543210FEDCBA123456789ABCDEF098765")
	kVar.Mod(kVar, GrumpkinCfg.N)
	qVar := GrumpkinCfg.EcMul(kVar, pVar)
	wVCore, _ := buildOptVarBaseWitness(GrumpkinCfg, kVar, pVar, qVar)
	wELM := buildOptZeroCommitterELMWitness(GrumpkinCfg, kVar, pVar, qVar)
	benchPair("varbase_opt_core", "BN254/Grumpkin(j=0)", &OptSuperWindowedVarBaseCoreCircuit{Cfg: GrumpkinCfg}, wVCore)
	benchPair("varbase_opt_zero_committer_elm", "BN254/Grumpkin(j=0)", &OptZeroCommitterELMVarBaseCircuit{Cfg: GrumpkinCfg}, wELM)

	// 3. Single ECDSA 6D Core (2,852 R1CS) & Public 256-bit (3,940 R1CS)
	tup1 := makeECDSATuple(GrumpkinCfg, 7, 17, 107)
	wECore, wEPub := buildOptMinkowski6DECDSAWitness(GrumpkinCfg, tup1)
	benchPair("ecdsa_opt_6d_core", "BN254/Grumpkin(j=0)", &OptMinkowski6DECDSACoreCircuit{Cfg: GrumpkinCfg}, wECore)
	benchPair("ecdsa_opt_6d_public_256bit", "BN254/Grumpkin(j=0)", &OptMinkowski6DECDSAPublicCircuit{Cfg: GrumpkinCfg}, wEPub)

	// 4. Batch ECDSA M=4
	tups4 := make([]ecdsaTestTuple, 4)
	for m := 0; m < 4; m++ {
		tups4[m] = makeECDSATuple(GrumpkinCfg, int64(m+1), int64(m+30), int64(m+300))
	}
	wB4 := buildOptBatchECDSAWitness(GrumpkinCfg, tups4)
	benchPair("batch_ecdsa_opt_M4", "BN254/Grumpkin(j=0)", NewEmptyOptBatchECDSACircuit(GrumpkinCfg, 4), wB4)

	// 5. Official gnark v0.16.5 std/signature/ecdsa Baseline (M=1 and M=4)
	cOff1, wOff1 := makeOfficialECDSAWork(t, 1)
	benchPair("official_gnark_ecdsa_M1", "BN254/EmulatedSecp256k1", cOff1, wOff1)
	cOff4, wOff4 := makeOfficialECDSAWork(t, 4)
	benchPair("official_gnark_ecdsa_M4", "BN254/EmulatedSecp256k1", cOff4, wOff4)

	// =========================================================================
	// PART 3: Plonk (KZG) Negative Soundness Verification (100% Rejection!)
	// =========================================================================
	plonkSoundness := make(map[string]bool)
	{
		// Compile & Setup Plonk for ecdsa_opt_6d_public_256bit
		ccsE, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, &OptMinkowski6DECDSAPublicCircuit{Cfg: GrumpkinCfg})
		if err != nil {
			t.Fatalf("plonk neg compile: %v", err)
		}
		srsE, srsLagE, err := unsafekzg.NewSRS(ccsE)
		if err != nil {
			t.Fatalf("plonk neg srs: %v", err)
		}
		pkE, vkE, err := plonk.Setup(ccsE, srsE, srsLagE)
		if err != nil {
			t.Fatalf("plonk neg setup: %v", err)
		}

		// Valid proof first
		fwGood, _ := frontend.NewWitness(wEPub, ecc.BN254.ScalarField())
		proofGood, err := plonk.Prove(ccsE, pkE, fwGood)
		if err != nil {
			t.Fatalf("plonk good prove: %v", err)
		}

		// Attack 1: Forged signature (s + 1) -> plonk.Prove MUST reject!
		wBadS := *wEPub
		wBadS.SLo128 = new(big.Int).Add(wEPub.SLo128.(*big.Int), big.NewInt(1))
		fwBadS, _ := frontend.NewWitness(&wBadS, ecc.BN254.ScalarField())
		if _, err := plonk.Prove(ccsE, pkE, fwBadS); err == nil {
			t.Fatalf("PLONK SOUNDNESS BREACH: accepted forged signature s+1!")
		}
		plonkSoundness["plonk_ecdsa_forged_sig_s_plus_1_rejected"] = true

		// Attack 2: Manipulated divisor witness U[0][0] + 1 -> plonk.Prove MUST reject!
		wBadDiv := *wEPub
		wBadDiv.U[0][0] = GrumpkinCfg.ModQ(new(big.Int).Add(wEPub.U[0][0].(*big.Int), big.NewInt(1)))
		fwBadDiv, _ := frontend.NewWitness(&wBadDiv, ecc.BN254.ScalarField())
		if _, err := plonk.Prove(ccsE, pkE, fwBadDiv); err == nil {
			t.Fatalf("PLONK SOUNDNESS BREACH: accepted manipulated divisor witness U[0][0]+1!")
		}
		plonkSoundness["plonk_ecdsa_manipulated_divisor_witness_rejected"] = true

		// Attack 3: Valid proof verified against tampered public message hash z+1 -> plonk.Verify MUST reject!
		wBadPub := *wEPub
		wBadPub.ZLo128 = new(big.Int).Add(wEPub.ZLo128.(*big.Int), big.NewInt(1))
		badPubWit, _ := frontend.NewWitness(&wBadPub, ecc.BN254.ScalarField(), frontend.PublicOnly())
		if err := plonk.Verify(proofGood, vkE, badPubWit); err == nil {
			t.Fatalf("PLONK SOUNDNESS BREACH: Verify accepted tampered public message hash z+1!")
		}
		plonkSoundness["plonk_ecdsa_verify_tampered_public_z_rejected"] = true

		// Attack 4: Fixed-base 451 forged leaf point -> plonk.Prove MUST reject!
		ccsF, _ := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, &MixedPi37Radix5NonzeroCircuit{Cfg: GrumpkinCfg})
		srsF, srsLagF, _ := unsafekzg.NewSRS(ccsF)
		pkF, _, _ := plonk.Setup(ccsF, srsF, srsLagF)
		wBadLeaf := *wMixNZ
		badLeafPt := GrumpkinCfg.EcMul(big.NewInt(11), gGrump)
		wBadLeaf.LeafX[0], wBadLeaf.LeafY[0] = badLeafPt.X, badLeafPt.Y
		fwBadLeaf, _ := frontend.NewWitness(&wBadLeaf, ecc.BN254.ScalarField())
		if _, err := plonk.Prove(ccsF, pkF, fwBadLeaf); err == nil {
			t.Fatalf("PLONK SOUNDNESS BREACH: fixed_mixed_pi37 accepted forged leaf point!")
		}
		plonkSoundness["plonk_fixed451_forged_leaf_rejected"] = true
	}
	fmt.Println("[PASS] All 4 Plonk (KZG) negative soundness attacks REJECTED 100%!")

	// =========================================================================
	// PART 4: Real K = 16 & K = 64 Signature secp256k1 <-> secq256k1 Nova IVC + Decider
	// =========================================================================
	fmt.Println("==============================================================================================================================")
	fmt.Println("YOL 1 DELIVERABLE 2 — REAL K=16 & K=64 SIGNATURE secp256k1 <-> secq256k1 NOVA IVC CHAIN + DECIDER BENCHMARKS")
	fmt.Println("==============================================================================================================================")

	csF1R1CS, err := frontend.Compile(bw6, r1cs.NewBuilder, &Secp256k1ECDSAIVCPrimaryStepCircuit{})
	if err != nil {
		t.Fatalf("compile F1 R1CS: %v", err)
	}
	csF1SCS, err := frontend.Compile(bw6, scs.NewBuilder, &Secp256k1ECDSAIVCPrimaryStepCircuit{})
	if err != nil {
		t.Fatalf("compile F1 SCS: %v", err)
	}
	csF2R1CS, err := frontend.Compile(bw6, r1cs.NewBuilder, &Secq256k1ECDSAIVCSecondaryStepCircuit{})
	if err != nil {
		t.Fatalf("compile F2 R1CS: %v", err)
	}
	csF2SCS, err := frontend.Compile(bw6, scs.NewBuilder, &Secq256k1ECDSAIVCSecondaryStepCircuit{})
	if err != nil {
		t.Fatalf("compile F2 SCS: %v", err)
	}
	fmt.Printf("[IVC STEP] Primary F_1 (Full ECDSA + secp256k1 Fold)  : %d R1CS | %d SCS (ZERO non-native!)\n",
		csF1R1CS.GetNbConstraints(), csF1SCS.GetNbConstraints())
	fmt.Printf("[IVC STEP] Secondary F_2 (ECDSA Scalar + secq256k1)   : %d R1CS | %d SCS (ZERO non-native!)\n",
		csF2R1CS.GetNbConstraints(), csF2SCS.GetNbConstraints())

	// Generate 64 real cryptographic secp256k1 ECDSA signatures!
	all64Sigs := make([]ecdsaTestTuple, 64)
	for i := 0; i < 64; i++ {
		all64Sigs[i] = makeRealSecp256k1ECDSATuple(t, fmt.Sprintf("yol1-nova-ivc64-real-secp256k1-sig-%02d", i+1))
	}

	var ivcBenchRows []IVCChainBenchRow
	var acc64Honest ivcFinalAccumulator

	for _, K := range []int{16, 64} {
		acc := runRealSecpSecqNovaIVCChain(t, all64Sigs[:K], 0, "")
		if acc.FailedAtStep != 0 {
			t.Fatalf("honest K=%d IVC chain failed at step %d: %s", K, acc.FailedAtStep, acc.FailReason)
		}
		if K == 64 {
			acc64Honest = acc
		}
		fmt.Printf("[IVC K=%2d] Fold-Only: %7.2fms (%5.2f ms/sig) | Full F1+F2 R1CS Solve: %8.2fms (%5.2f ms/sig)\n",
			K, acc.FoldOnlyMs, acc.FoldOnlyMs/float64(K), acc.FullSolveMs, acc.FullSolveMs/float64(K))

		// Final Compression (Decider) on BN254 — BOTH Groth16 & Plonk KZG!
		decAssign := buildDeciderAssignment(acc)
		decG16 := runBN254Groth16Bench(t, fmt.Sprintf("nova_ivc_decider_K%d", K), "BN254/Decider(SecpFp+Fr+MSM)", &NovaIVCDeciderCircuit{}, decAssign)
		decPlonk := runBN254PlonkKZGBench(t, fmt.Sprintf("nova_ivc_decider_K%d", K), "BN254/Decider(SecpFp+Fr+MSM)", &NovaIVCDeciderCircuit{}, decAssign)

		ivcBenchRows = append(ivcBenchRows, IVCChainBenchRow{
			K:                     K,
			PrimaryF1R1CS:         csF1R1CS.GetNbConstraints(),
			PrimaryF1SCS:          csF1SCS.GetNbConstraints(),
			SecondaryF2R1CS:       csF2R1CS.GetNbConstraints(),
			SecondaryF2SCS:        csF2SCS.GetNbConstraints(),
			FoldOnlyTotalMs:       acc.FoldOnlyMs,
			FoldOnlyMsPerSig:      acc.FoldOnlyMs / float64(K),
			FullStepSolveTotalMs:  acc.FullSolveMs,
			FullStepSolveMsPerSig: acc.FullSolveMs / float64(K),
			DeciderGroth16:        decG16,
			DeciderPlonkKZG:       decPlonk,
			AllStepsVerified:      true,
		})
	}

	// =========================================================================
	// PART 5: IVC Negative Soundness — 37th of 64 Signatures Corrupted!
	// =========================================================================
	ivcSoundness := make(map[string]bool)

	// Attack A: 37th signature has forged s_37' = s_37 + 1 -> MUST fail at EXACTLY step 37!
	resCorrupt37S := runRealSecpSecqNovaIVCChain(t, all64Sigs, 37, "sig_s_plus_1")
	if resCorrupt37S.FailedAtStep != 37 {
		t.Fatalf("IVC SOUNDNESS BREACH: 37th forged sig (s+1) expected failure at step 37, got %d (%s)",
			resCorrupt37S.FailedAtStep, resCorrupt37S.FailReason)
	}
	fmt.Printf("[PASS] IVC-64 Attack A (37th sig s+1): %s\n", resCorrupt37S.FailReason)
	ivcSoundness["ivc64_corrupt_sig37_s_plus_1_rejected_at_step37"] = true

	// Attack B: 37th signature has wrong message z_37' = z_37 + 1 -> MUST fail at EXACTLY step 37!
	resCorrupt37Z := runRealSecpSecqNovaIVCChain(t, all64Sigs, 37, "msg_z_plus_1")
	if resCorrupt37Z.FailedAtStep != 37 {
		t.Fatalf("IVC SOUNDNESS BREACH: 37th wrong msg (z+1) expected failure at step 37, got %d (%s)",
			resCorrupt37Z.FailedAtStep, resCorrupt37Z.FailReason)
	}
	fmt.Printf("[PASS] IVC-64 Attack B (37th msg z+1): %s\n", resCorrupt37Z.FailReason)
	ivcSoundness["ivc64_corrupt_sig37_z_plus_1_rejected_at_step37"] = true

	// Attack C: Direct F_1 ECDSA step rejection when 37th signature is corrupted (bypassing pre-check)
	{
		bad37 := all64Sigs[36]
		_, wHonest37 := buildOptMinkowski6DECDSAWitness(Secp256k1Cfg, bad37)
		wBad37 := *wHonest37
		wBad37.SLo128 = new(big.Int).Add(wHonest37.SLo128.(*big.Int), big.NewInt(1))
		if err := test.IsSolved(&OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg}, &wBad37, ecc.SECP256K1.BaseField()); err == nil {
			t.Fatalf("IVC F_1 ECDSA circuit accepted forged 37th signature!")
		}
		ivcSoundness["ivc64_f1_direct_sig37_forged_rejected"] = true
	}

	// Attack D: Decider rejects tampered accumulator EAccN[0]+1 in BOTH Groth16 and Plonk!
	{
		badAcc := acc64Honest
		badAcc.EAccN[0] = Secp256k1Cfg.ModN(new(big.Int).Add(acc64Honest.EAccN[0], big.NewInt(1)))
		badDecAssign := buildDeciderAssignment(badAcc)

		ccsDG, _ := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, &NovaIVCDeciderCircuit{})
		pkDG, _, _ := groth16.Setup(ccsDG)
		fwBadDG, _ := frontend.NewWitness(badDecAssign, ecc.BN254.ScalarField())
		if _, err := groth16.Prove(ccsDG, pkDG, fwBadDG); err == nil {
			t.Fatalf("DECIDER GROTH16 SOUNDNESS BREACH: accepted tampered EAccN[0]+1!")
		}
		ivcSoundness["decider_groth16_tampered_acc_rejected"] = true

		ccsDP, _ := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, &NovaIVCDeciderCircuit{})
		srsDP, srsLagDP, _ := unsafekzg.NewSRS(ccsDP)
		pkDP, _, _ := plonk.Setup(ccsDP, srsDP, srsLagDP)
		fwBadDP, _ := frontend.NewWitness(badDecAssign, ecc.BN254.ScalarField())
		if _, err := plonk.Prove(ccsDP, pkDP, fwBadDP); err == nil {
			t.Fatalf("DECIDER PLONK SOUNDNESS BREACH: accepted tampered EAccN[0]+1!")
		}
		ivcSoundness["decider_plonk_tampered_acc_rejected"] = true
	}
	fmt.Println("[PASS] All IVC-64 (step-37 corruption) & Decider (Groth16 + Plonk) soundness tests PASSED 100%!")

	// =========================================================================
	// Export Complete Telemetry JSON to ../go_yol1_out.json
	// =========================================================================
	report := Yol1GoReport{
		GnarkVersion:         "v0.16.5",
		GoVersion:            runtime.Version(),
		Arch:                 runtime.GOARCH,
		NumCPU:               runtime.NumCPU(),
		SecpR1CSCounts:       secpR1CS,
		SecpSCSCounts:        secpSCS,
		Groth16Benchmarks:    grothRows,
		PlonkKZGBenchmarks:   plonkRows,
		IVCBenchmarks:        ivcBenchRows,
		PlonkSoundnessChecks: plonkSoundness,
		IVCSoundnessChecks:   ivcSoundness,
	}
	outBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		t.Fatalf("marshal report: %v", err)
	}
	if err := os.WriteFile("../go_yol1_out.json", outBytes, 0o644); err != nil {
		t.Fatalf("write ../go_yol1_out.json: %v", err)
	}
	fmt.Println("[PASS] Wrote ../go_yol1_out.json successfully!")
}
