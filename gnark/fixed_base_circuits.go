package yol1_zk_plonk_lean4_ivc64

import (
	"math/big"

	"github.com/consensys/gnark/frontend"
)

// =============================================================================
// 1. Previous Record Fixed-Base [d]G == Q: Mu6-Cubic Radix-5 (452 / 456 R1CS)
//    Parametrized over any j=0 curve cfg (Secp256k1Cfg or GrumpkinCfg)
// =============================================================================

type Mu6Radix5NonzeroCircuit struct {
	Cfg   *CurveCfg           `gnark:"-"`
	QX    frontend.Variable   `gnark:",public"`
	QY    frontend.Variable   `gnark:",public"`
	LeafX [57]frontend.Variable
	LeafY [57]frontend.Variable
}

func (c *Mu6Radix5NonzeroCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

func verifyMu6Radix5Leaves57(e *r1cEnforcer, cfg *CurveCfg, lx, ly [57]frontend.Variable) {
	api := e.api
	for j := 0; j < 56; j++ {
		x, y := lx[j], ly[j]
		x2 := api.Mul(x, x)
		u := api.Mul(x2, x)
		e.mulEq(y, y, api.Add(u, cfg.B))
		u2 := api.Mul(u, u)

		qc := cfg.Radix5QuadU56[j]
		q1 := api.Add(qc.C0, api.Add(api.Mul(qc.C1, u), u2))
		q2 := api.Add(qc.D0, api.Add(api.Mul(qc.D1, u), u2))
		e.mulEq(q1, q2, 0)
	}
	x56, y56 := lx[56], ly[56]
	x56Sq := api.Mul(x56, x56)
	e.mulEq(x56Sq, x56, cfg.Radix5TopU56)
	e.mulEq(y56, y56, cfg.Radix5TopY56Sq)
}

func (c *Mu6Radix5NonzeroCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	verifyMu6Radix5Leaves57(e, cfg, c.LeafX, c.LeafY)

	xLo, yLo := c.LeafX[0], c.LeafY[0]
	for j := 1; j < 55; j++ {
		xLo, yLo = ecChordDyadicSound(api, xLo, yLo, c.LeafX[j], c.LeafY[j])
	}
	xHi, yHi := ecChordDyadicSound(api, c.LeafX[55], c.LeafY[55], c.LeafX[56], c.LeafY[56])

	invDx := api.Inverse(api.Sub(xHi, xLo))
	lam := api.Mul(api.Sub(yHi, yLo), invDx)
	e.mulEq(lam, lam, api.Add(api.Add(xLo, xHi), c.QX))
	e.mulEq(lam, api.Sub(xLo, c.QX), api.Add(yLo, c.QY))
	return nil
}

type Mu6Radix5FullCircuit struct {
	Cfg   *CurveCfg           `gnark:"-"`
	QX    frontend.Variable   `gnark:",public"`
	QY    frontend.Variable   `gnark:",public"`
	LeafX [57]frontend.Variable
	LeafY [57]frontend.Variable
}

func (c *Mu6Radix5FullCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

func (c *Mu6Radix5FullCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	verifyMu6Radix5Leaves57(e, cfg, c.LeafX, c.LeafY)

	xLo, yLo := c.LeafX[0], c.LeafY[0]
	for j := 1; j < 55; j++ {
		xLo, yLo = ecChordDyadicSound(api, xLo, yLo, c.LeafX[j], c.LeafY[j])
	}
	xHi, yHi := ecChordDyadicSound(api, c.LeafX[55], c.LeafY[55], c.LeafX[56], c.LeafY[56])

	dx := api.Sub(xHi, xLo)
	isInf := api.IsZero(dx)
	e.mulEq(isInf, api.Add(yLo, yHi), 0)
	safeDx := api.Add(dx, isInf)
	lam := api.DivUnchecked(api.Sub(yHi, yLo), safeDx)
	xRaw := api.Sub(api.Mul(lam, lam), api.Add(xLo, xHi))
	yRaw := api.Sub(api.Mul(lam, api.Sub(xLo, xRaw)), yLo)
	notInf := api.Sub(1, isInf)
	e.mulEq(notInf, xRaw, c.QX)
	e.mulEq(notInf, yRaw, c.QY)
	return nil
}

// =============================================================================
// 2. NEW HAT 1 WORLD RECORD: Mixed Eisenstein pi_37^47 * 5^3 + mu_6
//    51 Leaves (3x D_u=4 + 47x D_u=6 + 1x D_u=1) => 451 R1CS (1<=d<n) / 455 R1CS (0<=d<n)!
//    - Beats previous 452/456 R1CS record with 4.5x tighter collision norm margin (0.0645 vs 0.2911)!
// =============================================================================

type MixedPi37Radix5NonzeroCircuit struct {
	Cfg   *CurveCfg           `gnark:"-"`
	QX    frontend.Variable   `gnark:",public"`
	QY    frontend.Variable   `gnark:",public"`
	LeafX [51]frontend.Variable
	LeafY [51]frontend.Variable
}

func (c *MixedPi37Radix5NonzeroCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

func verifyMixed51Leaves(e *r1cEnforcer, cfg *CurveCfg, lx, ly [51]frontend.Variable) {
	api := e.api
	// j = 0..2: Radix-5 (D_u = 4, 24 units) -> 5 R1CS / leaf
	for j := 0; j < 3; j++ {
		x, y := lx[j], ly[j]
		x2 := api.Mul(x, x)
		u := api.Mul(x2, x)
		e.mulEq(y, y, api.Add(u, cfg.B))
		u2 := api.Mul(u, u)

		qc := cfg.Mixed51Quad3[j]
		q1 := api.Add(qc.C0, api.Add(api.Mul(qc.C1, u), u2))
		q2 := api.Add(qc.D0, api.Add(api.Mul(qc.D1, u), u2))
		e.mulEq(q1, q2, 0)
	}
	// j = 3..49: Split Eisenstein prime pi_37 = 7 + 3*omega (D_u = 6, 36 units) -> 6 R1CS / leaf!
	// Cost breakdown: x2 (1), u=x2*x (1), y^2=u+b (1), u2=u^2 (1), t=Q1(u)*Q2(u) (1), t*Q3(u)=0 (1)
	for j := 3; j < 50; j++ {
		x, y := lx[j], ly[j]
		x2 := api.Mul(x, x)
		u := api.Mul(x2, x)
		e.mulEq(y, y, api.Add(u, cfg.B))
		u2 := api.Mul(u, u)

		hc := cfg.Mixed51Hex47[j-3]
		q1 := api.Add(hc.C0, api.Add(api.Mul(hc.C1, u), u2))
		q2 := api.Add(hc.D0, api.Add(api.Mul(hc.D1, u), u2))
		q3 := api.Add(hc.E0, api.Add(api.Mul(hc.E1, u), u2))
		t12 := api.Mul(q1, q2)
		e.mulEq(t12, q3, 0)
	}
	// j = 50: Top mu_6 orbit (D_u = 1, 6 units) -> 3 R1CS
	x50, y50 := lx[50], ly[50]
	x50Sq := api.Mul(x50, x50)
	e.mulEq(x50Sq, x50, cfg.Mixed51TopU)
	e.mulEq(y50, y50, cfg.Mixed51TopYSq)
}

func (c *MixedPi37Radix5NonzeroCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	verifyMixed51Leaves(e, cfg, c.LeafX, c.LeafY)

	// Lo tower: j = 0..48 (49 leaves -> 48 collision-free 3-R1CS chords, loNormR = 0.0645 < 1!)
	xLo, yLo := c.LeafX[0], c.LeafY[0]
	for j := 1; j < 49; j++ {
		xLo, yLo = ecChordDyadicSound(api, xLo, yLo, c.LeafX[j], c.LeafY[j])
	}
	// Hi tower: j = 49, 50 (1 collision-free 3-R1CS chord: max_norm(d49) = 9 < 37 = N(pi_37)!)
	xHi, yHi := ecChordDyadicSound(api, c.LeafX[49], c.LeafY[49], c.LeafX[50], c.LeafY[50])

	invDx := api.Inverse(api.Sub(xHi, xLo))
	lam := api.Mul(api.Sub(yHi, yLo), invDx)
	e.mulEq(lam, lam, api.Add(api.Add(xLo, xHi), c.QX))
	e.mulEq(lam, api.Sub(xLo, c.QX), api.Add(yLo, c.QY))
	return nil
}

type MixedPi37Radix5FullCircuit struct {
	Cfg   *CurveCfg           `gnark:"-"`
	QX    frontend.Variable   `gnark:",public"`
	QY    frontend.Variable   `gnark:",public"`
	LeafX [51]frontend.Variable
	LeafY [51]frontend.Variable
}

func (c *MixedPi37Radix5FullCircuit) cfg() *CurveCfg {
	InitHat1Tables()
	if c.Cfg != nil {
		return c.Cfg
	}
	return Secp256k1Cfg
}

func (c *MixedPi37Radix5FullCircuit) Define(api frontend.API) error {
	cfg := c.cfg()
	e := newR1CEnforcer(api)
	verifyMixed51Leaves(e, cfg, c.LeafX, c.LeafY)

	xLo, yLo := c.LeafX[0], c.LeafY[0]
	for j := 1; j < 49; j++ {
		xLo, yLo = ecChordDyadicSound(api, xLo, yLo, c.LeafX[j], c.LeafY[j])
	}
	xHi, yHi := ecChordDyadicSound(api, c.LeafX[49], c.LeafY[49], c.LeafX[50], c.LeafY[50])

	dx := api.Sub(xHi, xLo)
	isInf := api.IsZero(dx)
	e.mulEq(isInf, api.Add(yLo, yHi), 0)
	safeDx := api.Add(dx, isInf)
	lam := api.DivUnchecked(api.Sub(yHi, yLo), safeDx)
	xRaw := api.Sub(api.Mul(lam, lam), api.Add(xLo, xHi))
	yRaw := api.Sub(api.Mul(lam, api.Sub(xLo, xRaw)), yLo)
	notInf := api.Sub(1, isInf)
	e.mulEq(notInf, xRaw, c.QX)
	e.mulEq(notInf, yRaw, c.QY)
	return nil
}

// =============================================================================
// Witness Decomposers for Fixed-Base Circuits
// =============================================================================

func isMu6ZOmega(z zOmega) bool {
	if !z.A.IsInt64() || !z.B.IsInt64() {
		return false
	}
	a, b := z.A.Int64(), z.B.Int64()
	return a*a-a*b+b*b == 1
}

func (cfg *CurveCfg) DecomposeMu6Radix5Leaves57(d *big.Int) [57]affinePt {
	dMod := cfg.ModN(d)
	_, _, r0, r1 := EisensteinDivVoronoi(dMod, big.NewInt(0), cfg.FrobAN, cfg.FrobBN)
	five := big.NewInt(5)

	for _, sh := range cfg.PiShifts {
		ca := new(big.Int).Add(r0, sh.A)
		cb := new(big.Int).Add(r1, sh.B)
		var digs [57]zOmega
		ok := true
		for j := 0; j < 56; j++ {
			mA := new(big.Int).Mod(ca, five).Int64()
			if mA < 0 {
				mA += 5
			}
			mB := new(big.Int).Mod(cb, five).Int64()
			if mB < 0 {
				mB += 5
			}
			if mA == 0 && mB == 0 {
				ok = false
				break
			}
			dg := Radix5ModLookup[[2]int64{mA, mB}]
			digs[j] = dg
			ca = new(big.Int).Quo(new(big.Int).Sub(ca, dg.A), five)
			cb = new(big.Int).Quo(new(big.Int).Sub(cb, dg.B), five)
		}
		if !ok || !isMu6ZOmega(zOmega{A: ca, B: cb}) {
			continue
		}
		digs[56] = zOmega{A: ca, B: cb}

		var pts [57]affinePt
		scLo := big.NewInt(0)
		p5 := big.NewInt(1)
		for j := 0; j < 57; j++ {
			dg := digs[j]
			pts[j] = cfg.Radix5PtCache[j][[2]int64{dg.A.Int64(), dg.B.Int64()}]
			if j < 55 {
				scJ := cfg.ModN(new(big.Int).Mul(new(big.Int).Add(dg.A, new(big.Int).Mul(dg.B, cfg.Lambda)), p5))
				scLo = cfg.ModN(new(big.Int).Add(scLo, scJ))
			}
			p5 = cfg.ModN(new(big.Int).Mul(p5, five))
		}
		twoScLo := cfg.ModN(new(big.Int).Mul(big.NewInt(2), scLo))
		if dMod.Sign() != 0 && twoScLo.Cmp(dMod) == 0 {
			continue
		}
		return pts
	}
	panic("DecomposeMu6Radix5Leaves57 failed")
}

func (cfg *CurveCfg) DecomposeMixed51Leaves(d *big.Int) [51]affinePt {
	dMod := cfg.ModN(d)
	_, _, r0, r1 := EisensteinDivVoronoi(dMod, big.NewInt(0), cfg.FrobAN, cfg.FrobBN)
	five := big.NewInt(5)
	thirtySeven := big.NewInt(37)
	pi37Sc := cfg.ModN(new(big.Int).Add(Pi37Elem.A, new(big.Int).Mul(Pi37Elem.B, cfg.Lambda)))

	for _, sh := range cfg.PiShifts {
		cur := zOmega{A: new(big.Int).Add(r0, sh.A), B: new(big.Int).Add(r1, sh.B)}
		var digs [51]zOmega
		ok := true
		for j := 0; j < 3; j++ {
			mA := new(big.Int).Mod(cur.A, five).Int64()
			if mA < 0 {
				mA += 5
			}
			mB := new(big.Int).Mod(cur.B, five).Int64()
			if mB < 0 {
				mB += 5
			}
			if mA == 0 && mB == 0 {
				ok = false
				break
			}
			dg := Radix5ModLookup[[2]int64{mA, mB}]
			digs[j] = dg
			cur = zOmega{
				A: new(big.Int).Quo(new(big.Int).Sub(cur.A, dg.A), five),
				B: new(big.Int).Quo(new(big.Int).Sub(cur.B, dg.B), five),
			}
		}
		if !ok {
			continue
		}
		for j := 3; j < 50; j++ {
			mA := new(big.Int).Mod(cur.A, thirtySeven).Int64()
			mB := new(big.Int).Mod(cur.B, thirtySeven).Int64()
			res := ((mA + mB*Pi37LamMod37) % 37 + 37) % 37
			if res == 0 {
				ok = false
				break
			}
			dg := Pi37ModLookup[res]
			digs[j] = dg
			diff := zOmega{A: new(big.Int).Sub(cur.A, dg.A), B: new(big.Int).Sub(cur.B, dg.B)}
			cur = zDivExact(diff, Pi37Elem)
		}
		if !ok || !isMu6ZOmega(cur) {
			continue
		}
		digs[50] = cur

		var pts [51]affinePt
		scLo := big.NewInt(0)
		mult := big.NewInt(1)
		for j := 0; j < 51; j++ {
			dg := digs[j]
			pts[j] = cfg.Mixed51PtCache[j][[2]int64{dg.A.Int64(), dg.B.Int64()}]
			if j < 49 {
				scJ := cfg.ModN(new(big.Int).Mul(new(big.Int).Add(dg.A, new(big.Int).Mul(dg.B, cfg.Lambda)), mult))
				scLo = cfg.ModN(new(big.Int).Add(scLo, scJ))
			}
			if j < 3 {
				mult = cfg.ModN(new(big.Int).Mul(mult, five))
			} else if j < 50 {
				mult = cfg.ModN(new(big.Int).Mul(mult, pi37Sc))
			}
		}
		twoScLo := cfg.ModN(new(big.Int).Mul(big.NewInt(2), scLo))
		if dMod.Sign() != 0 && twoScLo.Cmp(dMod) == 0 {
			continue
		}
		return pts
	}
	panic("DecomposeMixed51Leaves failed")
}
