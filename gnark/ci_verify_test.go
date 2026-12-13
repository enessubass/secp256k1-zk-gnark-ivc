package secp256k1zk

import (
	"fmt"
	"math/big"
	"testing"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/frontend/cs/scs"
	"github.com/consensys/gnark/test"
)

// TestNativeConstraints compiles and verifies exact R1CS and SCS constraint counts
// and solves real secp256k1 witnesses directly over secp256k1's base field F_p.
func TestNativeConstraints(t *testing.T) {
	InitHat1Tables()
	secpFp := ecc.SECP256K1.BaseField()
	bw6 := ecc.BW6_761.ScalarField()

	checkCount := func(label string, field *big.Int, c frontend.Circuit, wantR1CS, wantSCS int) {
		t.Helper()
		csR, err := frontend.Compile(field, r1cs.NewBuilder, c)
		if err != nil {
			t.Fatalf("r1cs compile %s: %v", label, err)
		}
		csS, err := frontend.Compile(field, scs.NewBuilder, c)
		if err != nil {
			t.Fatalf("scs compile %s: %v", label, err)
		}
		gotR, gotS := csR.GetNbConstraints(), csS.GetNbConstraints()
		fmt.Printf("[VERIFY] %-34s | R1CS: %7d | SCS: %7d\n", label, gotR, gotS)
		if wantR1CS > 0 && gotR != wantR1CS {
			t.Fatalf("%s R1CS mismatch: got %d, want %d", label, gotR, wantR1CS)
		}
		if wantSCS > 0 && gotS != wantSCS {
			t.Fatalf("%s SCS mismatch: got %d, want %d", label, gotS, wantSCS)
		}
	}

	// Native secp256k1 circuits (compiled over BW6_761 scalar field for gnark builder compatibility,
	// and solved directly over secp256k1 F_p below via gnark test.IsSolved).
	checkCount("fixed_mixed_pi37_radix5_nonzero", bw6, &MixedPi37Radix5NonzeroCircuit{Cfg: Secp256k1Cfg}, 451, 1199)
	checkCount("fixed_mixed_pi37_radix5_full", bw6, &MixedPi37Radix5FullCircuit{Cfg: Secp256k1Cfg}, 455, 1207)
	checkCount("varbase_opt_core", bw6, &OptSuperWindowedVarBaseCoreCircuit{Cfg: Secp256k1Cfg}, 1519, 3943)
	checkCount("varbase_opt_public_256bit", bw6, &OptSuperWindowedVarBasePublicCircuit{Cfg: Secp256k1Cfg}, 1877, 5082)
	checkCount("varbase_opt_uncommitted_elm", bw6, &OptZeroCommitterELMVarBaseCircuit{Cfg: Secp256k1Cfg}, 1981, 5173)
	checkCount("ecdsa_opt_6d_core", bw6, &OptMinkowski6DECDSACoreCircuit{Cfg: Secp256k1Cfg}, 2852, 9040)
	checkCount("ecdsa_opt_6d_public_256bit", bw6, &OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg}, 3888, 11089)
	checkCount("ivc_primary_F1", bw6, &Secp256k1ECDSAIVCPrimaryStepCircuit{}, 7776, 18785)
	checkCount("ivc_secondary_F2", bw6, &Secq256k1ECDSAIVCSecondaryStepCircuit{}, 3828, 7621)

	// Solve genuine secp256k1 witnesses directly over secp256k1 base field F_p.
	gSecp := affinePt{X: Secp256k1Cfg.GX, Y: Secp256k1Cfg.GY}
	d := mustHex("123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0")
	d.Mod(d, Secp256k1Cfg.N)
	q := Secp256k1Cfg.EcMul(d, gSecp)
	wMixNZ, wMixFull := buildMixed51Witness(Secp256k1Cfg, d, q)
	if err := test.IsSolved(&MixedPi37Radix5NonzeroCircuit{Cfg: Secp256k1Cfg}, wMixNZ, secpFp); err != nil {
		t.Fatalf("fixed_mixed_pi37_radix5_nonzero failed over secp256k1 F_p: %v", err)
	}
	if err := test.IsSolved(&MixedPi37Radix5FullCircuit{Cfg: Secp256k1Cfg}, wMixFull, secpFp); err != nil {
		t.Fatalf("fixed_mixed_pi37_radix5_full failed over secp256k1 F_p: %v", err)
	}

	pVar := Secp256k1Cfg.EcMul(big.NewInt(1337), gSecp)
	kVar := mustHex("210FEDCBA123456789ABCDEF09876543210FEDCBA123456789ABCDEF098765")
	kVar.Mod(kVar, Secp256k1Cfg.N)
	qVar := Secp256k1Cfg.EcMul(kVar, pVar)
	wVCore, wVPub := buildOptVarBaseWitness(Secp256k1Cfg, kVar, pVar, qVar)
	wELM := buildOptZeroCommitterELMWitness(Secp256k1Cfg, kVar, pVar, qVar)
	if err := test.IsSolved(&OptSuperWindowedVarBaseCoreCircuit{Cfg: Secp256k1Cfg}, wVCore, secpFp); err != nil {
		t.Fatalf("varbase_opt_core failed over secp256k1 F_p: %v", err)
	}
	if err := test.IsSolved(&OptSuperWindowedVarBasePublicCircuit{Cfg: Secp256k1Cfg}, wVPub, secpFp); err != nil {
		t.Fatalf("varbase_opt_public_256bit failed over secp256k1 F_p: %v", err)
	}
	if err := test.IsSolved(&OptZeroCommitterELMVarBaseCircuit{Cfg: Secp256k1Cfg}, wELM, secpFp); err != nil {
		t.Fatalf("varbase_opt_uncommitted_elm failed over secp256k1 F_p: %v", err)
	}

	// Real secp256k1 ECDSA signature solved natively over F_p.
	realSig := makeRealSecp256k1ECDSATuple(t, "ci-native-secp256k1-ecdsa-vector-01")
	wECore, wEPub := buildOptMinkowski6DECDSAWitness(Secp256k1Cfg, realSig)
	if err := test.IsSolved(&OptMinkowski6DECDSACoreCircuit{Cfg: Secp256k1Cfg}, wECore, secpFp); err != nil {
		t.Fatalf("ecdsa_opt_6d_core failed over secp256k1 F_p: %v", err)
	}
	if err := test.IsSolved(&OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg}, wEPub, secpFp); err != nil {
		t.Fatalf("ecdsa_opt_6d_public_256bit failed over secp256k1 F_p: %v", err)
	}
}

// TestNativeSoundness checks that forged witnesses and tampered signatures are rejected over secp256k1 F_p.
func TestNativeSoundness(t *testing.T) {
	InitHat1Tables()
	secpFp := ecc.SECP256K1.BaseField()
	gSecp := affinePt{X: Secp256k1Cfg.GX, Y: Secp256k1Cfg.GY}

	// 1. Forged leaf point in fixed-base 451-R1CS tower must fail.
	d := mustHex("123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0")
	d.Mod(d, Secp256k1Cfg.N)
	q := Secp256k1Cfg.EcMul(d, gSecp)
	wMixNZ, _ := buildMixed51Witness(Secp256k1Cfg, d, q)
	wBadLeaf := *wMixNZ
	badLeaf := Secp256k1Cfg.EcMul(big.NewInt(11), gSecp)
	wBadLeaf.LeafX[0], wBadLeaf.LeafY[0] = badLeaf.X, badLeaf.Y
	if err := test.IsSolved(&MixedPi37Radix5NonzeroCircuit{Cfg: Secp256k1Cfg}, &wBadLeaf, secpFp); err == nil {
		t.Fatalf("SOUNDNESS BREACH: fixed_mixed_pi37 accepted forged leaf point")
	}

	// 2. Forged ECDSA signature (s + 1) must fail.
	realSig := makeRealSecp256k1ECDSATuple(t, "ci-soundness-secp256k1-vector-01")
	_, wEPub := buildOptMinkowski6DECDSAWitness(Secp256k1Cfg, realSig)
	wBadS := *wEPub
	wBadS.SLo128 = new(big.Int).Add(wEPub.SLo128.(*big.Int), big.NewInt(1))
	if err := test.IsSolved(&OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg}, &wBadS, secpFp); err == nil {
		t.Fatalf("SOUNDNESS BREACH: ECDSA circuit accepted forged signature s+1")
	}

	// 3. Manipulated Karatsuba divisor witness U[0][0] + 1 must fail.
	wBadDiv := *wEPub
	wBadDiv.U[0][0] = Secp256k1Cfg.ModQ(new(big.Int).Add(wEPub.U[0][0].(*big.Int), big.NewInt(1)))
	if err := test.IsSolved(&OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg}, &wBadDiv, secpFp); err == nil {
		t.Fatalf("SOUNDNESS BREACH: ECDSA circuit accepted tampered divisor witness")
	}

	// 4. Tampered message hash (z + 1) must fail.
	wBadZ := *wEPub
	wBadZ.ZLo128 = new(big.Int).Add(wEPub.ZLo128.(*big.Int), big.NewInt(1))
	if err := test.IsSolved(&OptMinkowski6DECDSAPublicCircuit{Cfg: Secp256k1Cfg}, &wBadZ, secpFp); err == nil {
		t.Fatalf("SOUNDNESS BREACH: ECDSA circuit accepted tampered message hash z+1")
	}
}

// TestIVC64Soundness runs a genuine 64-signature secp256k1 <-> secq256k1 Nova IVC folding chain
// and verifies rejection when the 37th signature is corrupted.
func TestIVC64Soundness(t *testing.T) {
	InitHat1Tables()
	sigs := make([]ecdsaTestTuple, 64)
	for i := 0; i < 64; i++ {
		sigs[i] = makeRealSecp256k1ECDSATuple(t, fmt.Sprintf("ci-ivc64-secp256k1-sig-%02d", i+1))
	}

	acc := runRealSecpSecqNovaIVCChain(t, sigs, 0, "")
	if acc.FailedAtStep != 0 {
		t.Fatalf("honest K=64 IVC chain failed at step %d: %s", acc.FailedAtStep, acc.FailReason)
	}
	fmt.Printf("[IVC-64 PASS] Fold: %.2fms (%.2f ms/sig) | Full F1+F2 solve: %.2fms (%.2f ms/sig)\n",
		acc.FoldOnlyMs, acc.FoldOnlyMs/64.0, acc.FullSolveMs, acc.FullSolveMs/64.0)

	badS := runRealSecpSecqNovaIVCChain(t, sigs, 37, "sig_s_plus_1")
	if badS.FailedAtStep != 37 {
		t.Fatalf("IVC SOUNDNESS BREACH: corrupted sig 37 (s+1) expected failure at step 37, got %d", badS.FailedAtStep)
	}
	badZ := runRealSecpSecqNovaIVCChain(t, sigs, 37, "msg_z_plus_1")
	if badZ.FailedAtStep != 37 {
		t.Fatalf("IVC SOUNDNESS BREACH: corrupted sig 37 (z+1) expected failure at step 37, got %d", badZ.FailedAtStep)
	}
}
