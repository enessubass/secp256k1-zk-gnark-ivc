package yol1_zk_plonk_lean4_ivc64

import (
	"math/big"
	"sort"

	"github.com/consensys/gnark/constraint"
	"github.com/consensys/gnark/frontend"
)

// =============================================================================
// Shared j=0 Curve Configuration (secp256k1, secq256k1, BN254-Grumpkin)
// =============================================================================

type affinePt struct {
	X   *big.Int
	Y   *big.Int
	Inf bool
}

type zOmega struct {
	A *big.Int
	B *big.Int
}

type bitRun struct {
	hi     int
	lo     int
	bitVal uint
}

type radixQuadConst struct {
	C0, C1 *big.Int
	D0, D1 *big.Int
}

type radixHexConst struct {
	C0, C1 *big.Int
	D0, D1 *big.Int
	E0, E1 *big.Int
}

type CurveCfg struct {
	Name   string
	Q      *big.Int // Base field prime
	N      *big.Int // Group order prime
	B      *big.Int // Curve constant b mod Q (y^2 = x^3 + b)
	GX, GY *big.Int
	Beta   *big.Int // Cube root of 1 in F_Q (phi(x,y) = (Beta*x, y))
	Lambda *big.Int // Cube root of 1 in F_N ([Lambda]P = phi(P))
	FrobAN *big.Int // pi_n = FrobAN + FrobBN * omega, N(pi_n) = N
	FrobBN *big.Int

	VoronoiAlpha256 [256]*big.Int
	VoronoiBeta256  [256]*big.Int
	nMinus1Runs     []bitRun

	// 4 deterministic NUMS blinders and precomputed powers
	BlindBase4    [4]affinePt
	BlindPow7_4   [4]affinePt // [2^7] B^(t) for LW=11, W=8 ECDSA
	BlindPow10_4  [4]affinePt // [2^10] B^(t) for LW=8, W=11 ECDSA
	BlindPow21_4  [4]affinePt // [2^21] B^(t) for LW=6 VarBase
	BlindPow65_4  [4]affinePt // [2^65] B^(t) for L=65 Zero-Committer ELM
	BlindPow88_4  [4]affinePt // [2^88] B^(t) for L=88 6D ECDSA
	BlindPow128_4 [4]affinePt // [2^128] B^(t) for L=128 VarBase & IVC

	// Precomputed [2^s]G and [2^s]phi(G) for s = 0..10 (22 constant points)
	FixedGPow11 [22]affinePt

	// Radix-5 (N=25, D_u=4) fixed-base tables (57 leaves: 56x D_u=4 + 1x mu_6)
	Radix5BasePts57 [57]affinePt
	Radix5QuadU56   [56]radixQuadConst
	Radix5TopU56    *big.Int
	Radix5TopY56Sq  *big.Int
	Radix5PtCache   [57]map[[2]int64]affinePt

	// Mixed pi_37^47 * 5^3 + mu_6 NEW WORLD RECORD fixed-base tables (51 leaves!)
	// Ordering: j=0..2 -> radix-5 (D_u=4), j=3..49 -> pi_37 (D_u=6), j=50 -> mu_6 (D_u=1)
	Mixed51BasePts [51]affinePt
	Mixed51Quad3   [3]radixQuadConst
	Mixed51Hex47   [47]radixHexConst
	Mixed51TopU    *big.Int
	Mixed51TopYSq  *big.Int
	Mixed51PtCache [51]map[[2]int64]affinePt

	PiShifts []zOmega
}

var (
	Secp256k1Cfg *CurveCfg
	Secq256k1Cfg *CurveCfg
	GrumpkinCfg  *CurveCfg

	Mu6Units        [6]zOmega
	Radix5ModLookup map[[2]int64]zOmega
	Pi37ModLookup   map[int64]zOmega
	Pi37LamMod37    int64
	Pi37Elem        zOmega

	hat1Ready bool
)

func mustHex(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 16)
	if !ok {
		panic("invalid hex: " + s)
	}
	return v
}

func mustDec(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic("invalid dec: " + s)
	}
	return v
}

func (cfg *CurveCfg) ModQ(v *big.Int) *big.Int {
	r := new(big.Int).Mod(v, cfg.Q)
	if r.Sign() < 0 {
		r.Add(r, cfg.Q)
	}
	return r
}

func (cfg *CurveCfg) ModN(v *big.Int) *big.Int {
	r := new(big.Int).Mod(v, cfg.N)
	if r.Sign() < 0 {
		r.Add(r, cfg.N)
	}
	return r
}

func (cfg *CurveCfg) InvModQ(v *big.Int) *big.Int {
	return new(big.Int).ModInverse(cfg.ModQ(v), cfg.Q)
}

func (cfg *CurveCfg) EcNeg(p affinePt) affinePt {
	if p.Inf {
		return p
	}
	return affinePt{X: new(big.Int).Set(p.X), Y: cfg.ModQ(new(big.Int).Neg(p.Y))}
}

func (cfg *CurveCfg) EcAdd(p1, p2 affinePt) affinePt {
	if p1.Inf {
		return p2
	}
	if p2.Inf {
		return p1
	}
	if p1.X.Cmp(p2.X) == 0 {
		sumY := cfg.ModQ(new(big.Int).Add(p1.Y, p2.Y))
		if sumY.Sign() == 0 {
			return affinePt{Inf: true}
		}
		num := cfg.ModQ(new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(p1.X, p1.X)))
		den := cfg.InvModQ(new(big.Int).Mul(big.NewInt(2), p1.Y))
		lam := cfg.ModQ(new(big.Int).Mul(num, den))
		x3 := cfg.ModQ(new(big.Int).Sub(new(big.Int).Mul(lam, lam), new(big.Int).Mul(big.NewInt(2), p1.X)))
		y3 := cfg.ModQ(new(big.Int).Sub(new(big.Int).Mul(lam, new(big.Int).Sub(p1.X, x3)), p1.Y))
		return affinePt{X: x3, Y: y3}
	}
	num := cfg.ModQ(new(big.Int).Sub(p2.Y, p1.Y))
	den := cfg.InvModQ(new(big.Int).Sub(p2.X, p1.X))
	lam := cfg.ModQ(new(big.Int).Mul(num, den))
	x3 := cfg.ModQ(new(big.Int).Sub(new(big.Int).Sub(new(big.Int).Mul(lam, lam), p1.X), p2.X))
	y3 := cfg.ModQ(new(big.Int).Sub(new(big.Int).Mul(lam, new(big.Int).Sub(p1.X, x3)), p1.Y))
	return affinePt{X: x3, Y: y3}
}

func (cfg *CurveCfg) EcMul(k *big.Int, p affinePt) affinePt {
	km := cfg.ModN(k)
	res := affinePt{Inf: true}
	cur := p
	for km.Sign() > 0 {
		if km.Bit(0) == 1 {
			res = cfg.EcAdd(res, cur)
		}
		cur = cfg.EcAdd(cur, cur)
		km.Rsh(km, 1)
	}
	return res
}

func (cfg *CurveCfg) EcDoublePow(p affinePt, d int) affinePt {
	cur := p
	for i := 0; i < d; i++ {
		cur = cfg.EcAdd(cur, cur)
	}
	return cur
}

func (cfg *CurveCfg) IsOnCurve(p affinePt) bool {
	if p.Inf {
		return true
	}
	lhs := cfg.ModQ(new(big.Int).Mul(p.Y, p.Y))
	x3 := cfg.ModQ(new(big.Int).Mul(new(big.Int).Mul(p.X, p.X), p.X))
	rhs := cfg.ModQ(new(big.Int).Add(x3, cfg.B))
	return lhs.Cmp(rhs) == 0
}

func zMul(x, y zOmega) zOmega {
	ac := new(big.Int).Mul(x.A, y.A)
	bd := new(big.Int).Mul(x.B, y.B)
	ad := new(big.Int).Mul(x.A, y.B)
	bc := new(big.Int).Mul(x.B, y.A)
	return zOmega{
		A: new(big.Int).Sub(ac, bd),
		B: new(big.Int).Sub(new(big.Int).Add(ad, bc), bd),
	}
}

func zDivExact(c, d zOmega) zOmega {
	nd := new(big.Int).Add(new(big.Int).Sub(new(big.Int).Mul(d.A, d.A), new(big.Int).Mul(d.A, d.B)), new(big.Int).Mul(d.B, d.B))
	num0 := new(big.Int).Add(new(big.Int).Mul(c.A, new(big.Int).Sub(d.A, d.B)), new(big.Int).Mul(c.B, d.B))
	num1 := new(big.Int).Sub(new(big.Int).Mul(c.B, d.A), new(big.Int).Mul(c.A, d.B))
	q0, r0 := new(big.Int).QuoRem(num0, nd, new(big.Int))
	q1, r1 := new(big.Int).QuoRem(num1, nd, new(big.Int))
	if r0.Sign() != 0 || r1.Sign() != 0 {
		panic("zDivExact: non-zero remainder")
	}
	return zOmega{A: q0, B: q1}
}

func EisensteinDivVoronoi(c0, c1, d0, d1 *big.Int) (q0, q1, r0, r1 *big.Int) {
	normD := new(big.Int).Sub(new(big.Int).Mul(d0, d0), new(big.Int).Mul(d0, d1))
	normD.Add(normD, new(big.Int).Mul(d1, d1))

	num0 := new(big.Int).Add(
		new(big.Int).Mul(c0, new(big.Int).Sub(d0, d1)),
		new(big.Int).Mul(c1, d1),
	)
	num1 := new(big.Int).Sub(new(big.Int).Mul(c1, d0), new(big.Int).Mul(c0, d1))

	q0Base := new(big.Int).Div(num0, normD)
	q1Base := new(big.Int).Div(num1, normD)

	var bestNorm *big.Int
	for dq0 := int64(-2); dq0 <= 2; dq0++ {
		for dq1 := int64(-2); dq1 <= 2; dq1++ {
			candQ0 := new(big.Int).Add(q0Base, big.NewInt(dq0))
			candQ1 := new(big.Int).Add(q1Base, big.NewInt(dq1))
			qd0 := new(big.Int).Sub(new(big.Int).Mul(candQ0, d0), new(big.Int).Mul(candQ1, d1))
			qd1 := new(big.Int).Add(new(big.Int).Mul(candQ0, d1), new(big.Int).Mul(candQ1, d0))
			qd1.Sub(qd1, new(big.Int).Mul(candQ1, d1))

			cr0 := new(big.Int).Sub(c0, qd0)
			cr1 := new(big.Int).Sub(c1, qd1)
			nr := new(big.Int).Sub(new(big.Int).Mul(cr0, cr0), new(big.Int).Mul(cr0, cr1))
			nr.Add(nr, new(big.Int).Mul(cr1, cr1))
			if bestNorm == nil || nr.Cmp(bestNorm) < 0 {
				bestNorm = nr
				q0, q1, r0, r1 = candQ0, candQ1, cr0, cr1
			}
		}
	}
	return q0, q1, r0, r1
}

func (cfg *CurveCfg) polyFromRootsModQ(roots []*big.Int) []*big.Int {
	poly := []*big.Int{big.NewInt(1)}
	for _, r := range roots {
		next := make([]*big.Int, len(poly)+1)
		for i := range next {
			next[i] = big.NewInt(0)
		}
		negR := cfg.ModQ(new(big.Int).Neg(r))
		for i, c := range poly {
			next[i] = cfg.ModQ(new(big.Int).Add(next[i], new(big.Int).Mul(c, negR)))
			next[i+1] = cfg.ModQ(new(big.Int).Add(next[i+1], c))
		}
		poly = next
	}
	return poly
}

func initCurveTables(cfg *CurveCfg, buildFixedBase bool) {
	zero := big.NewInt(0)
	for i := 0; i < 256; i++ {
		pow2 := new(big.Int).Lsh(big.NewInt(1), uint(i))
		_, _, ai, bi := EisensteinDivVoronoi(pow2, zero, cfg.FrobAN, cfg.FrobBN)
		cfg.VoronoiAlpha256[i] = ai
		cfg.VoronoiBeta256[i] = bi
	}

	nMinus1 := new(big.Int).Sub(cfg.N, big.NewInt(1))
	cfg.nMinus1Runs = nil
	hi := 255
	curBit := nMinus1.Bit(255)
	for i := 254; i >= 0; i-- {
		b := nMinus1.Bit(i)
		if b != curBit {
			cfg.nMinus1Runs = append(cfg.nMinus1Runs, bitRun{hi: hi, lo: i + 1, bitVal: curBit})
			hi = i
			curBit = b
		}
	}
	cfg.nMinus1Runs = append(cfg.nMinus1Runs, bitRun{hi: hi, lo: 0, bitVal: curBit})

	gPt := affinePt{X: cfg.GX, Y: cfg.GY}
	blinderScalars := []string{
		"71938471928374918237491823749182374918237491823749182374918237",
		"83910293810293810293810293810293810293810293810293810293810299",
		"95127391827391827391827391827391827391827391827391827391827391",
		"61283918239182391823918239182391823918239182391823918239182397",
	}
	for t := 0; t < 4; t++ {
		bt := cfg.EcMul(mustDec(blinderScalars[t]), gPt)
		cfg.BlindBase4[t] = bt
		cfg.BlindPow7_4[t] = cfg.EcDoublePow(bt, 7)
		cfg.BlindPow10_4[t] = cfg.EcDoublePow(bt, 10)
		cfg.BlindPow21_4[t] = cfg.EcDoublePow(bt, 21)
		cfg.BlindPow65_4[t] = cfg.EcDoublePow(bt, 65)
		cfg.BlindPow88_4[t] = cfg.EcDoublePow(bt, 88)
		cfg.BlindPow128_4[t] = cfg.EcDoublePow(bt, 128)
	}

	curG := gPt
	for s := 0; s < 11; s++ {
		if s > 0 {
			curG = cfg.EcAdd(curG, curG)
		}
		cfg.FixedGPow11[2*s] = curG
		cfg.FixedGPow11[2*s+1] = affinePt{X: cfg.ModQ(new(big.Int).Mul(cfg.Beta, curG.X)), Y: curG.Y}
	}

	if !buildFixedBase {
		return
	}

	// Build Radix-5 (57 leaves) and Mixed pi_37^47 * 5^3 + mu_6 (51 leaves) fixed-base tables
	reps4 := [4]zOmega{
		{big.NewInt(1), big.NewInt(0)},
		{big.NewInt(1), big.NewInt(2)},
		{big.NewInt(2), big.NewInt(0)},
		{big.NewInt(3), big.NewInt(2)},
	}
	var all24 []zOmega
	for _, rep := range reps4 {
		for _, u := range Mu6Units {
			all24 = append(all24, zMul(rep, u))
		}
	}

	cur5 := gPt
	five := big.NewInt(5)
	for j := 0; j < 57; j++ {
		cfg.Radix5BasePts57[j] = cur5
		cfg.Radix5PtCache[j] = make(map[[2]int64]affinePt, 24)
		dl := all24
		if j == 56 {
			dl = Mu6Units[:]
		}
		for _, dg := range dl {
			sc := cfg.ModN(new(big.Int).Add(dg.A, new(big.Int).Mul(dg.B, cfg.Lambda)))
			cfg.Radix5PtCache[j][[2]int64{dg.A.Int64(), dg.B.Int64()}] = cfg.EcMul(sc, cur5)
		}
		cur5 = cfg.EcMul(five, cur5)
	}
	for j := 0; j < 56; j++ {
		uRoots := make([]*big.Int, 4)
		for m, rep := range reps4 {
			pt := cfg.Radix5PtCache[j][[2]int64{rep.A.Int64(), rep.B.Int64()}]
			uRoots[m] = new(big.Int).Exp(pt.X, big.NewInt(3), cfg.Q)
		}
		q1 := cfg.polyFromRootsModQ(uRoots[0:2])
		q2 := cfg.polyFromRootsModQ(uRoots[2:4])
		cfg.Radix5QuadU56[j] = radixQuadConst{C0: q1[0], C1: q1[1], D0: q2[0], D1: q2[1]}
	}
	g56 := cfg.Radix5BasePts57[56]
	cfg.Radix5TopU56 = new(big.Int).Exp(g56.X, big.NewInt(3), cfg.Q)
	cfg.Radix5TopY56Sq = cfg.ModQ(new(big.Int).Mul(g56.Y, g56.Y))

	// Build Mixed 51-leaf tables: j=0..2 -> radix-5 (D_u=4), j=3..49 -> pi_37 (D_u=6), j=50 -> mu_6 (D_u=1)
	// Extract the 6 canonical orbit representatives for pi_37 = 7 + 3*omega
	seenRes := make(map[int64]bool)
	var reps6 [6]zOmega
	repIdx := 0
	for r := int64(1); r < 37; r++ {
		if seenRes[r] {
			continue
		}
		dg := Pi37ModLookup[r]
		reps6[repIdx] = dg
		repIdx++
		for _, u := range Mu6Units {
			zu := zMul(dg, u)
			ru := ((zu.A.Int64() + zu.B.Int64()*Pi37LamMod37) % 37 + 37) % 37
			seenRes[ru] = true
		}
	}
	var all36 []zOmega
	for _, rep := range reps6 {
		for _, u := range Mu6Units {
			all36 = append(all36, zMul(rep, u))
		}
	}

	pi37Scalar := cfg.ModN(new(big.Int).Add(Pi37Elem.A, new(big.Int).Mul(Pi37Elem.B, cfg.Lambda)))
	curM := gPt
	for j := 0; j < 51; j++ {
		cfg.Mixed51BasePts[j] = curM
		cfg.Mixed51PtCache[j] = make(map[[2]int64]affinePt, 36)
		var dl []zOmega
		if j < 3 {
			dl = all24
		} else if j < 50 {
			dl = all36
		} else {
			dl = Mu6Units[:]
		}
		for _, dg := range dl {
			sc := cfg.ModN(new(big.Int).Add(dg.A, new(big.Int).Mul(dg.B, cfg.Lambda)))
			cfg.Mixed51PtCache[j][[2]int64{dg.A.Int64(), dg.B.Int64()}] = cfg.EcMul(sc, curM)
		}
		if j < 3 {
			curM = cfg.EcMul(five, curM)
		} else if j < 50 {
			curM = cfg.EcMul(pi37Scalar, curM)
		}
	}
	for j := 0; j < 3; j++ {
		uRoots := make([]*big.Int, 4)
		for m, rep := range reps4 {
			pt := cfg.Mixed51PtCache[j][[2]int64{rep.A.Int64(), rep.B.Int64()}]
			uRoots[m] = new(big.Int).Exp(pt.X, big.NewInt(3), cfg.Q)
		}
		q1 := cfg.polyFromRootsModQ(uRoots[0:2])
		q2 := cfg.polyFromRootsModQ(uRoots[2:4])
		cfg.Mixed51Quad3[j] = radixQuadConst{C0: q1[0], C1: q1[1], D0: q2[0], D1: q2[1]}
	}
	for j := 3; j < 50; j++ {
		uRoots := make([]*big.Int, 6)
		for m, rep := range reps6 {
			pt := cfg.Mixed51PtCache[j][[2]int64{rep.A.Int64(), rep.B.Int64()}]
			uRoots[m] = new(big.Int).Exp(pt.X, big.NewInt(3), cfg.Q)
		}
		q1 := cfg.polyFromRootsModQ(uRoots[0:2])
		q2 := cfg.polyFromRootsModQ(uRoots[2:4])
		q3 := cfg.polyFromRootsModQ(uRoots[4:6])
		cfg.Mixed51Hex47[j-3] = radixHexConst{
			C0: q1[0], C1: q1[1],
			D0: q2[0], D1: q2[1],
			E0: q3[0], E1: q3[1],
		}
	}
	g50 := cfg.Mixed51BasePts[50]
	cfg.Mixed51TopU = new(big.Int).Exp(g50.X, big.NewInt(3), cfg.Q)
	cfg.Mixed51TopYSq = cfg.ModQ(new(big.Int).Mul(g50.Y, g50.Y))

	type shiftItem struct {
		nrm int64
		sh  zOmega
	}
	piN := zOmega{A: cfg.FrobAN, B: cfg.FrobBN}
	var shItems []shiftItem
	for sa := int64(-22); sa <= 22; sa++ {
		for sb := int64(-22); sb <= 22; sb++ {
			nrm := sa*sa - sa*sb + sb*sb
			if nrm <= 400 {
				shItems = append(shItems, shiftItem{
					nrm: nrm,
					sh:  zMul(zOmega{A: big.NewInt(sa), B: big.NewInt(sb)}, piN),
				})
			}
		}
	}
	sort.Slice(shItems, func(i, j int) bool { return shItems[i].nrm < shItems[j].nrm })
	cfg.PiShifts = make([]zOmega, len(shItems))
	for i, it := range shItems {
		cfg.PiShifts[i] = it.sh
	}
}

func InitHat1Tables() {
	if hat1Ready {
		return
	}
	Mu6Units = [6]zOmega{
		{big.NewInt(1), big.NewInt(0)},
		{big.NewInt(-1), big.NewInt(0)},
		{big.NewInt(0), big.NewInt(1)},
		{big.NewInt(0), big.NewInt(-1)},
		{big.NewInt(1), big.NewInt(1)},
		{big.NewInt(-1), big.NewInt(-1)},
	}

	// Build global Radix-5 lookup
	reps4 := [4]zOmega{
		{big.NewInt(1), big.NewInt(0)},
		{big.NewInt(1), big.NewInt(2)},
		{big.NewInt(2), big.NewInt(0)},
		{big.NewInt(3), big.NewInt(2)},
	}
	Radix5ModLookup = make(map[[2]int64]zOmega, 24)
	for _, rep := range reps4 {
		for _, u := range Mu6Units {
			z := zMul(rep, u)
			rA := ((z.A.Int64() % 5) + 5) % 5
			rB := ((z.B.Int64() % 5) + 5) % 5
			Radix5ModLookup[[2]int64{rA, rB}] = z
		}
	}

	// Build global pi_37 = 7 + 3*omega lookup (3^-1 = 25 mod 37, lam = -7*25 = 10 mod 37, 10^2+10+1 = 111 = 3*37)
	Pi37Elem = zOmega{A: big.NewInt(7), B: big.NewInt(3)}
	Pi37LamMod37 = 10
	Pi37ModLookup = make(map[int64]zOmega, 36)
	bestNorm37 := make(map[int64]int64, 36)
	for x := int64(-8); x <= 8; x++ {
		for y := int64(-8); y <= 8; y++ {
			res := ((x + y*Pi37LamMod37) % 37 + 37) % 37
			if res == 0 {
				continue
			}
			nrm := x*x - x*y + y*y
			if prev, ok := bestNorm37[res]; !ok || nrm < prev {
				bestNorm37[res] = nrm
				Pi37ModLookup[res] = zOmega{A: big.NewInt(x), B: big.NewInt(y)}
			}
		}
	}

	// 1. secp256k1: E_7(F_p), order n
	secpP := mustHex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F")
	secpN := mustHex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141")
	secpBeta := mustHex("7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE")
	secpLam := mustHex("5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72")
	frobAP := mustDec("64502973549206556628585045361533709078")
	frobBP := mustDec("-303414439467246543595250775667605759171")

	Secp256k1Cfg = &CurveCfg{
		Name:   "secp256k1",
		Q:      secpP,
		N:      secpN,
		B:      big.NewInt(7),
		GX:     mustHex("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
		GY:     mustHex("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
		Beta:   secpBeta,
		Lambda: secpLam,
		FrobAN: new(big.Int).Sub(big.NewInt(1), frobAP),
		FrobBN: new(big.Int).Neg(frobBP),
	}
	initCurveTables(Secp256k1Cfg, true)

	// 2. secq256k1: E_7(F_n), order p (exact amicable cycle partner of secp256k1!)
	Secq256k1Cfg = &CurveCfg{
		Name:   "secq256k1",
		Q:      secpN,
		N:      secpP,
		B:      big.NewInt(7),
		GX:     big.NewInt(1),
		GY:     mustHex("0c7c97045a2074634909abdf82c9bd0248916189041f2af0c1b800d1ffc278c0"),
		Beta:   secpLam,
		Lambda: secpBeta,
		FrobAN: frobAP,
		FrobBN: frobBP,
	}
	initCurveTables(Secq256k1Cfg, false)

	// 3. Grumpkin: E_{-17}(F_{r_BN254}), order p_BN254 (native to BN254 Groth16!)
	bnR := mustDec("21888242871839275222246405745257275088548364400416034343698204186575808495617")
	bnP := mustDec("21888242871839275222246405745257275088696311157297823662689037894645226208583")
	GrumpkinCfg = &CurveCfg{
		Name:   "grumpkin",
		Q:      bnR,
		N:      bnP,
		B:      new(big.Int).Sub(bnR, big.NewInt(17)),
		GX:     big.NewInt(1),
		GY:     mustHex("2cf135e7506a45d632d270d45f1181294833fc48d823f272c"),
		Beta:   mustHex("b3c4d79d41a917585bfc41088d8daaa78b17ea66b99c90dd"),
		Lambda: mustHex("59e26bcea0d48bacd4f263f1acdb5c4f5763473177fffffe"),
		FrobAN: mustDec("147946756881789319010696353538189108491"),
		FrobBN: mustDec("9931322734385697762"),
	}
	initCurveTables(GrumpkinCfg, true)

	hat1Ready = true
}

// =============================================================================
// Exact Single-Row R1CS Enforcer (BlueprintGenericR1C) & Core Gadgets
// =============================================================================

type r1cEnforcer struct {
	api   frontend.API
	hasBP bool
	bpID  constraint.BlueprintID
	bp    constraint.BlueprintGenericR1C
}

func newR1CEnforcer(api frontend.API) *r1cEnforcer {
	e := &r1cEnforcer{api: api}
	if _, ok := api.Compiler().ToCanonicalVariable(0).(constraint.LinearExpression); ok {
		e.bpID = api.Compiler().AddBlueprint(&e.bp)
		e.hasBP = true
	}
	return e
}

func normalizeR1CLE(le constraint.LinearExpression) constraint.LinearExpression {
	out := make(constraint.LinearExpression, 0, len(le))
	for _, t := range le {
		if t.IsConstant() {
			if t.CID == constraint.CoeffIdZero {
				continue
			}
			t.VID = 0 // Map constant term to wire 0 (ONE wire) for gnark groth16.Setup compatibility
		}
		out = append(out, t)
	}
	return out
}

func (e *r1cEnforcer) mulEq(L, R, O frontend.Variable) {
	if e.hasBP {
		comp := e.api.Compiler()
		lLE := normalizeR1CLE(comp.ToCanonicalVariable(L).(constraint.LinearExpression))
		rLE := normalizeR1CLE(comp.ToCanonicalVariable(R).(constraint.LinearExpression))
		oLE := normalizeR1CLE(comp.ToCanonicalVariable(O).(constraint.LinearExpression))
		var calldata []uint32
		e.bp.CompressR1C(&constraint.R1C{L: lLE, R: rLE, O: oLE}, &calldata)
		comp.AddInstruction(e.bpID, calldata)
		return
	}
	e.api.AssertIsEqual(e.api.Mul(L, R), O)
}

func enforceOnCurveJ0(e *r1cEnforcer, bConst *big.Int, x, y frontend.Variable) {
	x2 := e.api.Mul(x, x)
	x3 := e.api.Mul(x2, x)
	e.mulEq(y, y, e.api.Add(x3, bConst))
}

func ecChordDyadicSound(api frontend.API, x1, y1, x2, y2 frontend.Variable) (frontend.Variable, frontend.Variable) {
	lam := api.DivUnchecked(api.Sub(y2, y1), api.Sub(x2, x1))
	x3 := api.Sub(api.Mul(lam, lam), api.Add(x1, x2))
	y3 := api.Sub(api.Mul(lam, api.Sub(x1, x3)), y1)
	return x3, y3
}

func ecDoubleCompleteJ0(api frontend.API, x1, y1 frontend.Variable) (frontend.Variable, frontend.Variable) {
	x1Sq := api.Mul(x1, x1)
	lam := api.DivUnchecked(api.Mul(3, x1Sq), api.Mul(2, y1))
	x3 := api.Sub(api.Mul(lam, lam), api.Mul(2, x1))
	y3 := api.Sub(api.Mul(lam, api.Sub(x1, x3)), y1)
	return x3, y3
}

func ecAddGuardedAffine4(api frontend.API, x1, y1, x2, y2 frontend.Variable) (frontend.Variable, frontend.Variable) {
	dx := api.Sub(x2, x1)
	_ = api.Inverse(dx)
	lam := api.DivUnchecked(api.Sub(y2, y1), dx)
	x3 := api.Sub(api.Mul(lam, lam), api.Add(x1, x2))
	y3 := api.Sub(api.Mul(lam, api.Sub(x1, x3)), y1)
	return x3, y3
}

func ecCondSubGuardedAffine6(api frontend.API, xA, yA, xB, yB, bit frontend.Variable) (frontend.Variable, frontend.Variable) {
	xSub, ySub := ecAddGuardedAffine4(api, xA, yA, xB, api.Neg(yB))
	xOut := api.Add(xA, api.Mul(bit, api.Sub(xSub, xA)))
	yOut := api.Add(yA, api.Mul(bit, api.Sub(ySub, yA)))
	return xOut, yOut
}

func ecDoubleAddGuardedELM6(api frontend.API, xA, yA, xS, yS frontend.Variable) (frontend.Variable, frontend.Variable) {
	dx1 := api.Sub(xS, xA)
	_ = api.Inverse(dx1)
	lam1 := api.DivUnchecked(api.Sub(yS, yA), dx1)
	xM := api.Sub(api.Mul(lam1, lam1), api.Add(xA, xS))
	u := api.DivUnchecked(api.Mul(-2, yA), api.Sub(xM, xA))
	lam2 := api.Sub(u, lam1)
	xOut := api.Sub(api.Mul(lam2, lam2), api.Add(xA, xM))
	yOut := api.Sub(api.Mul(lam2, api.Sub(xA, xOut)), yA)
	return xOut, yOut
}

func (cfg *CurveCfg) selectConstPt4(api frontend.API, pts [4]affinePt, b0, b1, b01 frontend.Variable) (frontend.Variable, frontend.Variable) {
	eval4 := func(c0, c1, c2, c3 *big.Int) frontend.Variable {
		d1 := cfg.ModQ(new(big.Int).Sub(c1, c0))
		d2 := cfg.ModQ(new(big.Int).Sub(c2, c0))
		d12 := cfg.ModQ(new(big.Int).Add(new(big.Int).Sub(new(big.Int).Sub(c3, c2), c1), c0))
		return api.Add(c0, api.Add(api.Mul(d1, b0), api.Add(api.Mul(d2, b1), api.Mul(d12, b01))))
	}
	return eval4(pts[0].X, pts[1].X, pts[2].X, pts[3].X),
		eval4(pts[0].Y, pts[1].Y, pts[2].Y, pts[3].Y)
}

func rangeCheckSigned(api frontend.API, v frontend.Variable, numBits int) {
	shift := new(big.Int).Lsh(big.NewInt(1), uint(numBits-1))
	_ = api.ToBinary(api.Add(v, shift), numBits)
}

func (cfg *CurveCfg) foldVoronoiBits(api frontend.API, kBits []frontend.Variable) (frontend.Variable, frontend.Variable) {
	var k0 frontend.Variable = 0
	var k1 frontend.Variable = 0
	for i := 0; i < 256; i++ {
		if cfg.VoronoiAlpha256[i].Sign() != 0 {
			k0 = api.Add(k0, api.Mul(kBits[i], cfg.VoronoiAlpha256[i]))
		}
		if cfg.VoronoiBeta256[i].Sign() != 0 {
			k1 = api.Add(k1, api.Mul(kBits[i], cfg.VoronoiBeta256[i]))
		}
	}
	return k0, k1
}

// enforceCanonicalScalar2x128LtNRunLengthOpt fuses every zero-run check `eq * sRun == 0`
// into a single R1CS row via r1cEnforcer.mulEq (~20 R1CS saved per scalar!).
func (cfg *CurveCfg) enforceCanonicalScalar2x128LtNRunLengthOpt(e *r1cEnforcer, kLo128, kHi128 frontend.Variable) []frontend.Variable {
	api := e.api
	bitsLo := api.ToBinary(kLo128, 128)
	bitsHi := api.ToBinary(kHi128, 128)
	bits := make([]frontend.Variable, 256)
	copy(bits[0:128], bitsLo)
	copy(bits[128:256], bitsHi)

	var eq frontend.Variable = 1
	for idx, r := range cfg.nMinus1Runs {
		lRun := r.hi - r.lo + 1
		var sRun frontend.Variable = 0
		for i := r.lo; i <= r.hi; i++ {
			sRun = api.Add(sRun, bits[i])
		}
		if r.bitVal == 0 {
			if idx == 0 {
				// Top zero-run (e.g. bits 255..254 on 254-bit Grumpkin): eq == 1 constant => sRun == 0!
				api.AssertIsEqual(sRun, 0)
			} else {
				e.mulEq(eq, sRun, 0)
			}
		} else {
			if idx == 0 || (idx == 1 && cfg.nMinus1Runs[0].bitVal == 0) {
				eq = api.IsZero(api.Sub(lRun, sRun))
			} else if r.lo > 0 {
				if lRun == 1 {
					eq = api.Mul(eq, bits[r.lo])
				} else {
					eq = api.IsZero(api.Sub(lRun+1, api.Add(eq, sRun)))
				}
			}
		}
	}
	return bits
}

// =============================================================================
// Exact Integral LLL (4D & 6D) + Ruffini Principal-Divisor Witness Builder
// =============================================================================

func IntegralLLL(basis [][]*big.Int) [][]*big.Int {
	n := len(basis)
	m := len(basis[0])
	B := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		B[i] = make([]*big.Int, m)
		for j := 0; j < m; j++ {
			B[i][j] = new(big.Int).Set(basis[i][j])
		}
	}
	d := make([]*big.Int, n+1)
	lam := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		lam[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			lam[i][j] = big.NewInt(0)
		}
	}
	dot := func(r1, r2 []*big.Int) *big.Int {
		s := big.NewInt(0)
		for c := 0; c < m; c++ {
			s.Add(s, new(big.Int).Mul(r1[c], r2[c]))
		}
		return s
	}
	floorDiv := func(a, b *big.Int) *big.Int {
		q, r := new(big.Int).QuoRem(a, b, new(big.Int))
		if r.Sign() < 0 {
			q.Sub(q, big.NewInt(1))
		}
		return q
	}

	d[0] = big.NewInt(1)
	d[1] = dot(B[0], B[0])
	for i := 2; i <= n; i++ {
		d[i] = big.NewInt(0)
	}

	redi := func(kk, ll int) {
		twoAbs := new(big.Int).Mul(big.NewInt(2), new(big.Int).Abs(lam[kk][ll]))
		if twoAbs.Cmp(d[ll+1]) > 0 {
			num := new(big.Int).Add(new(big.Int).Mul(big.NewInt(2), lam[kk][ll]), d[ll+1])
			den := new(big.Int).Mul(big.NewInt(2), d[ll+1])
			q := floorDiv(num, den)
			for c := 0; c < m; c++ {
				B[kk][c].Sub(B[kk][c], new(big.Int).Mul(q, B[ll][c]))
			}
			lam[kk][ll].Sub(lam[kk][ll], new(big.Int).Mul(q, d[ll+1]))
			for i := 0; i < ll; i++ {
				lam[kk][i].Sub(lam[kk][i], new(big.Int).Mul(q, lam[ll][i]))
			}
		}
	}

	k := 1
	kMax := 0
	for k < n {
		if k > kMax {
			kMax = k
			for j := 0; j <= k; j++ {
				u := dot(B[k], B[j])
				for i := 0; i < j; i++ {
					t1 := new(big.Int).Mul(d[i+1], u)
					t2 := new(big.Int).Mul(lam[k][i], lam[j][i])
					u = new(big.Int).Quo(new(big.Int).Sub(t1, t2), d[i])
				}
				if j < k {
					lam[k][j] = u
				} else {
					d[k+1] = u
				}
			}
		}
		redi(k, k-1)
		L := new(big.Int).Set(lam[k][k-1])
		lhs := new(big.Int).Mul(big.NewInt(4), new(big.Int).Add(new(big.Int).Mul(d[k-1], d[k+1]), new(big.Int).Mul(L, L)))
		rhs := new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(d[k], d[k]))
		if lhs.Cmp(rhs) < 0 {
			B[k], B[k-1] = B[k-1], B[k]
			for j := 0; j < k-1; j++ {
				lam[k][j], lam[k-1][j] = lam[k-1][j], lam[k][j]
			}
			bNew := new(big.Int).Quo(new(big.Int).Add(new(big.Int).Mul(d[k-1], d[k+1]), new(big.Int).Mul(L, L)), d[k])
			for i := k + 1; i <= kMax; i++ {
				t := new(big.Int).Set(lam[i][k])
				lam[i][k] = new(big.Int).Quo(new(big.Int).Sub(new(big.Int).Mul(d[k+1], lam[i][k-1]), new(big.Int).Mul(L, t)), d[k])
				lam[i][k-1] = new(big.Int).Quo(new(big.Int).Add(new(big.Int).Mul(d[k-1], t), new(big.Int).Mul(L, lam[i][k-1])), d[k])
			}
			d[k] = bNew
			if k > 1 {
				k--
			}
		} else {
			for lIdx := k - 2; lIdx >= 0; lIdx-- {
				redi(k, lIdx)
			}
			k++
		}
	}
	return B
}

func (cfg *CurveCfg) FindShort4DAmicableVector(kScalar *big.Int) (u0, u1, v0, v1 *big.Int) {
	negK := cfg.ModN(new(big.Int).Neg(kScalar))
	_, _, r0, r1 := EisensteinDivVoronoi(negK, big.NewInt(0), cfg.FrobAN, cfg.FrobBN)
	aMinusB := new(big.Int).Sub(cfg.FrobAN, cfg.FrobBN)
	basis := [][]*big.Int{
		{r0, r1, big.NewInt(1), big.NewInt(0)},
		{new(big.Int).Neg(r1), new(big.Int).Sub(r0, r1), big.NewInt(0), big.NewInt(1)},
		{cfg.FrobAN, cfg.FrobBN, big.NewInt(0), big.NewInt(0)},
		{new(big.Int).Neg(cfg.FrobBN), aMinusB, big.NewInt(0), big.NewInt(0)},
	}
	red := IntegralLLL(basis)
	return red[0][0], red[0][1], red[0][2], red[0][3]
}

func (cfg *CurveCfg) FindShort6DECDSAVector(z, r, s *big.Int) [6]*big.Int {
	invS := new(big.Int).ModInverse(cfg.ModN(s), cfg.N)
	uR := cfg.ModN(new(big.Int).Neg(new(big.Int).Mul(r, invS)))
	uZ := cfg.ModN(new(big.Int).Neg(new(big.Int).Mul(z, invS)))
	_, _, rho0, rho1 := EisensteinDivVoronoi(uR, big.NewInt(0), cfg.FrobAN, cfg.FrobBN)
	_, _, zet0, zet1 := EisensteinDivVoronoi(uZ, big.NewInt(0), cfg.FrobAN, cfg.FrobBN)
	aMinusB := new(big.Int).Sub(cfg.FrobAN, cfg.FrobBN)
	z0 := big.NewInt(0)

	basis := [][]*big.Int{
		{big.NewInt(1), z0, rho0, rho1, zet0, zet1},
		{z0, big.NewInt(1), new(big.Int).Neg(rho1), new(big.Int).Sub(rho0, rho1), new(big.Int).Neg(zet1), new(big.Int).Sub(zet0, zet1)},
		{z0, z0, cfg.FrobAN, cfg.FrobBN, z0, z0},
		{z0, z0, new(big.Int).Neg(cfg.FrobBN), aMinusB, z0, z0},
		{z0, z0, z0, z0, cfg.FrobAN, cfg.FrobBN},
		{z0, z0, z0, z0, new(big.Int).Neg(cfg.FrobBN), aMinusB},
	}
	red := IntegralLLL(basis)
	var out [6]*big.Int
	for i := 0; i < 6; i++ {
		out[i] = red[0][i]
	}
	return out
}

func SignedOddPack(val *big.Int, L int) (*big.Int, int64) {
	par := int64(0)
	if val.Bit(0) == 0 {
		par = 1
	}
	oddPart := new(big.Int).Sub(val, big.NewInt(par))
	bias := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(L)), big.NewInt(1))
	packed := new(big.Int).Rsh(new(big.Int).Add(oddPart, bias), 1)
	return packed, par
}

func (cfg *CurveCfg) polyAddFq(a, b []*big.Int) []*big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		s := big.NewInt(0)
		if i < len(a) {
			s.Add(s, a[i])
		}
		if i < len(b) {
			s.Add(s, b[i])
		}
		out[i] = cfg.ModQ(s)
	}
	return out
}

func (cfg *CurveCfg) polyMulLinFq(a []*big.Int, c1, c0 *big.Int) []*big.Int {
	out := make([]*big.Int, len(a)+1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	for i, v := range a {
		out[i] = cfg.ModQ(new(big.Int).Add(out[i], new(big.Int).Mul(v, c0)))
		out[i+1] = cfg.ModQ(new(big.Int).Add(out[i+1], new(big.Int).Mul(v, c1)))
	}
	return out
}

func (cfg *CurveCfg) polyDivXMinusRFq(a []*big.Int, r *big.Int) ([]*big.Int, bool) {
	k := len(a) - 1
	q := make([]*big.Int, k)
	rem := new(big.Int).Set(a[k])
	for i := k - 1; i >= 0; i-- {
		q[i] = new(big.Int).Set(rem)
		rem = cfg.ModQ(new(big.Int).Add(a[i], new(big.Int).Mul(rem, r)))
	}
	if rem.Sign() != 0 {
		return nil, false
	}
	for len(q) > 1 && q[len(q)-1].Sign() == 0 {
		q = q[:len(q)-1]
	}
	return q, true
}

// BuildWindowDivisorWitness constructs principal-divisor polynomials U(x), monic V(x)
// on E_b(F_q): y^2 = x^3 + b for A_m = [2]T + sum_{q in dPts} q.
func (cfg *CurveCfg) BuildWindowDivisorWitness(tPt affinePt, dPts []affinePt) (affinePt, []*big.Int, []*big.Int, bool) {
	if tPt.Inf || tPt.Y.Sign() == 0 {
		return affinePt{}, nil, nil, false
	}
	lamT := cfg.ModQ(new(big.Int).Mul(
		new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(tPt.X, tPt.X)),
		cfg.InvModQ(new(big.Int).Mul(big.NewInt(2), tPt.Y)),
	))
	u := []*big.Int{cfg.ModQ(new(big.Int).Sub(tPt.Y, new(big.Int).Mul(lamT, tPt.X))), lamT}
	v := []*big.Int{big.NewInt(1)}
	s := cfg.EcAdd(tPt, tPt)
	if s.Inf {
		return affinePt{}, nil, nil, false
	}
	for _, q := range dPts {
		if q.Inf {
			return affinePt{}, nil, nil, false
		}
		var lam *big.Int
		if s.X.Cmp(q.X) == 0 {
			if cfg.ModQ(new(big.Int).Add(s.Y, q.Y)).Sign() == 0 {
				return affinePt{}, nil, nil, false
			}
			lam = cfg.ModQ(new(big.Int).Mul(
				new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(s.X, s.X)),
				cfg.InvModQ(new(big.Int).Mul(big.NewInt(2), s.Y)),
			))
		} else {
			lam = cfg.ModQ(new(big.Int).Mul(new(big.Int).Sub(q.Y, s.Y), cfg.InvModQ(new(big.Int).Sub(q.X, s.X))))
		}
		c1 := lam
		c0 := cfg.ModQ(new(big.Int).Sub(s.Y, new(big.Int).Mul(lam, s.X)))

		vShift3 := make([]*big.Int, len(v)+3)
		for i := 0; i < 3; i++ {
			vShift3[i] = big.NewInt(0)
		}
		for i, coeff := range v {
			vShift3[i+3] = coeff
		}
		vTimesB := make([]*big.Int, len(v))
		for i, coeff := range v {
			vTimesB[i] = cfg.ModQ(new(big.Int).Mul(cfg.B, coeff))
		}
		vx3PlusB := cfg.polyAddFq(vShift3, vTimesB)
		uNum := cfg.polyAddFq(cfg.polyMulLinFq(u, c1, c0), vx3PlusB)
		vNum := cfg.polyAddFq(u, cfg.polyMulLinFq(v, c1, c0))

		var ok bool
		u, ok = cfg.polyDivXMinusRFq(uNum, s.X)
		if !ok {
			return affinePt{}, nil, nil, false
		}
		v, ok = cfg.polyDivXMinusRFq(vNum, s.X)
		if !ok {
			return affinePt{}, nil, nil, false
		}
		s = cfg.EcAdd(s, q)
		if s.Inf {
			return affinePt{}, nil, nil, false
		}
	}
	mDeg := len(dPts) / 2
	if len(v) != mDeg+1 || v[mDeg].Sign() == 0 {
		return affinePt{}, nil, nil, false
	}
	invLead := cfg.InvModQ(v[mDeg])
	for i := range u {
		u[i] = cfg.ModQ(new(big.Int).Mul(u[i], invLead))
	}
	for i := range v {
		v[i] = cfg.ModQ(new(big.Int).Mul(v[i], invLead))
	}
	for len(u) < mDeg+2 {
		u = append(u, big.NewInt(0))
	}
	return s, u, v[:mDeg], true
}
