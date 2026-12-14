# Arithmetic Circuits for `secp256k1`: Mixed-Eisenstein Towers, Karatsuba Divisor Compression, Nova IVC, and Lean 4 Formalization

[![CI](https://github.com/enessubass/secp256k1-zk-gnark-ivc/actions/workflows/ci.yml/badge.svg)](https://github.com/enessubass/secp256k1-zk-gnark-ivc/actions/workflows/ci.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25203344.svg)](https://doi.org/10.5281/zenodo.25203344) ![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg) ![Go](https://img.shields.io/badge/Go-1.27-00ADD8.svg) ![Lean 4](https://img.shields.io/badge/Lean-4.36.0%20(0%20sorry)-purple.svg) ![gnark](https://img.shields.io/badge/gnark-v0.16.5-green.svg)

**Author:** [Enes Subas](https://github.com/enessubass) · **DOI:** [`10.5281/zenodo.25203344`](https://doi.org/10.5281/zenodo.25203344) · **Paper:** [`paper.pdf`](paper/paper.pdf) / [`paper.tex`](paper/paper.tex) · **License:** [MIT](LICENSE)

Standalone Go (`consensys/gnark v0.16.5`) implementation and Mathlib-free `Lean 4.36.0` formalization of native-field `secp256k1` arithmetic circuits, `secp256k1 <-> secq256k1` Nova IVC batch ECDSA verification with an `O(1)` BN254 Decider, and negative soundness checks.

---

## Key Verified Results (Apples-to-Apples)

### 1. Native `secp256k1` Base-Field ($\mathbb{F}_p$) Circuits

All native constraint counts below are compiled in `gnark v0.16.5` and solved directly over `ecc.SECP256K1.BaseField()` in CI (`TestNativeConstraints`).

| Operation (Native `secp256k1` $\mathbb{F}_p$) | This Work (R1CS) | This Work (Plonk SCS) | Prior Reference (Native `secp256k1` / `secq256k1`) |
| :--- | ---: | ---: | :--- |
| Fixed-Base $[d]G = Q$ ($1 \le d < n$, $\pi_{37}^{47}\cdot 5^3 + \mu_6$) | **451** | **1,199** | `444` R1CS counting bound for quadratic-factored $\mu_6$-orbit towers |
| Fixed-Base $[d]G = Q$ ($0 \le d < n$) | **455** | **1,207** | `448` R1CS template counting bound |
| Variable-Base $[k]P = Q$ (Core, Karatsuba divisor) | **1,519** | **3,943** | `spartan-ecdsa` (`Secp256k1Mul`): `~3,011` R1CS |
| Variable-Base $[k]P = Q$ (Full public 256-bit) | **1,877** | **5,082** | `spartan-ecdsa` (`Secp256k1Mul`): `~3,011` R1CS |
| Variable-Base $[k]P = Q$ (Uncommitted ELM-6) | **1,981** | **5,173** | No Pedersen commitment gadget required |
| Single ECDSA (6D Minkowski core) | **2,852** | **9,040** | `spartan-ecdsa` (`eff-ecdsa`): `~3,039` R1CS (precomputed $T, U$) |
| Single ECDSA (Full public 256-bit, standard $R = [u_1]G + [u_2]\mathrm{PK}$) | **3,888** | **11,089** | `spartan-ecdsa` (full standard ECDSA): `~14,533` R1CS |

### 2. Real `secp256k1` ECDSA Verification on BN254 (Apples-to-Apples)

To verify authentic `secp256k1` ECDSA signatures on BN254 (where `secp256k1` is non-native), we fold $K$ real signatures over the amicable cycle `secp256k1 <-> secq256k1` ($F_1 = 7{,}776$ R1CS, $F_2 = 3{,}828$ R1CS, zero non-native arithmetic inside the cycle) and compress the final accumulator once via an `O(1)` BN254 Decider (`600,738` R1CS / `2,090,555` SCS):

| Batch Size ($K$ Real `secp256k1` Sigs on BN254) | Official `gnark v0.16.5` Emulated ECDSA (BN254) | This Work: `secp256k1 <-> secq256k1` Nova IVC + `O(1)` BN254 Decider |
| :--- | :--- | :--- |
| $K = 1$ | **183,544 R1CS** (`1.08–1.34 s` Groth16 prove) | `600,738` R1CS *(single-sig overhead; break-even is $K = 4$)* |
| $K = 4$ | `657,845` R1CS (`2.62–3.01 s` Groth16 prove) | **`600,738` R1CS** (`O(1)` Decider) |
| $K = 16$ | `2,434,328` R1CS (`13.23 s` prove, `17.68 GB` RAM) | **`600,738` R1CS** (`3.25 s` total Groth16, `2.00 ms` verify — **4.05× fewer BN254 constraints, 4.07× faster**) |
| $K = 64$ | `~9.6M` R1CS (linearly scaling emulated batch) | **`600,738` R1CS** (`5.41 s` total Groth16 = `84.5 ms/sig`, `196 B`, `2.00 ms` verify; `1.52 ms` Plonk KZG verify) |

> **Scope Note:** `gnark/benchmark_test.go` also includes native-field BN254 Groth16/Plonk prover timings instantiated on the $j=0$ BN254 cycle twin **Grumpkin** ($E_{-17}(\mathbb{F}_{r_{\mathrm{BN254}}})$) purely to measure native-field prover throughput on BN254. Grumpkin is a different elliptic curve group than `secp256k1` and is never compared as a drop-in replacement for emulated `secp256k1` verification on BN254.

### 3. Formal Verification & Automated CI

- **Lean 4 (`lean4/Secp256k1Zk/`):** 25 kernel-checked theorems in standalone Mathlib-free `Lean 4.36.0` (`0 sorry`, `0` custom axioms via `#print axioms`), covering $\mathbb{Z}[\omega]$ tower collision-freedom, the `444`-R1CS model-specific counting bound, bidirectional `6 <-> 10` R1CS Karatsuba divisor equivalence, ELM-6 soundness, and arbitrary $K$-step Nova Relaxed-R1CS folding soundness.
- **Negative Soundness Tests:** CI verifies exact native R1CS/SCS counts, real `secp256k1` witness solving over $\mathbb{F}_p$, forged leaf/signature/divisor/hash rejections (`TestNativeSoundness`), and `K = 64` IVC chain rejection when the 37th signature is corrupted (`TestIVC64Soundness`).

---

## Directory Structure

```text
secp256k1-zk-gnark-ivc/
├── LICENSE
├── README.md
├── CITATION.cff
├── paper/
│   ├── paper.tex                      # Self-contained LaTeX manuscript
│   ├── paper.pdf                      # Compiled PDF
│   └── references.bib
├── gnark/                             # Standalone Go / consensys/gnark v0.16.5 package
│   ├── go.mod
│   ├── go.sum
│   ├── r1cs_primitives.go             # BlueprintGenericR1C mulEq, normalizeR1CLE, ELM-6, MiMC-7
│   ├── fixed_base_circuits.go         # Mixed Eisenstein pi_37^47 * 5^3 + mu_6 (451/455 R1CS)
│   ├── varbase_ecdsa_circuits.go      # Karatsuba divisor var-base & 6D Minkowski ECDSA
│   ├── ivc_folding_64_cycle.go        # secp256k1 <-> secq256k1 Nova IVC + O(1) BN254 Decider
│   ├── ci_verify_test.go              # Fast CI verification (~24s): counts, F_p solving, IVC-64 soundness
│   └── benchmark_test.go              # Full end-to-end wall-clock benchmark suite
└── lean4/                             # Standalone Mathlib-free Lean 4.36.0 formalization
    ├── lean-toolchain
    ├── lakefile.toml
    ├── Secp256k1Zk.lean
    └── Secp256k1Zk/
        ├── MixedEisensteinTower.lean  # Norm dominance, collision-freedom, 451 R1CS & 444 bound
        ├── KaratsubaDivisorELM.lean   # Bidirectional 6 <-> 10 R1CS divisor & ELM-6 soundness
        ├── NovaRelaxedR1CS.lean       # General-dimension Relaxed R1CS & K-step IVC induction
        └── AxiomAudit.lean            # Compile-time #print axioms check (25 theorems, 0 sorry)
```

---

## Quick Verification

### 1. Build & Audit Lean 4 Proofs (~2 seconds)

```bash
cd lean4
lake build
```

### 2. Run Native `secp256k1` Constraint & Soundness Suite (~24 seconds)

```bash
cd gnark
go test -v -run "TestNativeConstraints|TestNativeSoundness|TestIVC64Soundness" ./...
```

### 3. Run Full Benchmark Suite (incl. BN254 Decider Groth16 & Plonk KZG)

```bash
cd gnark
go test -v -timeout 30m -run TestFullPlonkGroth16AndIVC64Suite ./...
```

---

## Citation

```bibtex
@misc{subas2026secp256k1zk,
  author       = {Enes Subas},
  title        = {Mixed-Eisenstein Fixed-Base Towers and Karatsuba Principal-Divisor Compression for Native {secp256k1} Arithmetic Circuits},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25203344},
  url          = {https://doi.org/10.5281/zenodo.25203344}
}
```
