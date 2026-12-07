# Artifact: Near-Lower-Bound Arithmetic Circuits for `secp256k1` (gnark v0.16.5 + Nova IVC + Lean 4.36.0)

[![CI](https://github.com/enessubass/secp256k1-zk-gnark-ivc/actions/workflows/ci.yml/badge.svg)](https://github.com/enessubass/secp256k1-zk-gnark-ivc/actions/workflows/ci.yml) ![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg) ![Go](https://img.shields.io/badge/Go-1.27-00ADD8.svg) ![Lean 4](https://img.shields.io/badge/Lean-4.36.0%20(0%20sorry)-purple.svg) ![gnark](https://img.shields.io/badge/gnark-v0.16.5-green.svg)

**Author:** [Enes Subas](https://github.com/enessubass) | **Repository:** `enessubass/secp256k1-zk-gnark-ivc` | **Paper:** [`paper.pdf`](paper/paper.pdf) / [`paper.tex`](paper/paper.tex)


This self-contained artifact accompanies the paper **"Near-Lower-Bound Arithmetic Circuits for `secp256k1`: Mixed-Eisenstein Towers, Karatsuba Divisor Compression, Zero-Non-Native Nova IVC, and Lean 4 Formal Soundness"**.

All code is completely standalone (zero external absolute-path dependencies) and released under the [MIT License](LICENSE).

## Directory Structure

```text
artifact/
├── LICENSE
├── README.md
├── gnark/                          # Standalone Go / consensys/gnark v0.16.5 package
│   ├── go.mod                      # Pinned to gnark v0.16.5
│   ├── go.sum
│   ├── r1cs_primitives.go          # BlueprintGenericR1C mulEq, normalizeR1CLE, ELM-6, MiMC-7
│   ├── fixed_base_circuits.go      # Mixed Eisenstein pi_37^47 * 5^3 + mu_6 (451/455 R1CS)
│   ├── varbase_ecdsa_circuits.go   # Karatsuba divisor var-base (1,519/1,877/1,981) & ECDSA (2,852/3,888)
│   ├── ivc_folding_64_cycle.go     # secp256k1 <-> secq256k1 Nova IVC (K=16, 64) + O(1) BN254 Decider
│   └── yol1_benchmark_test.go      # End-to-end Plonk KZG + Groth16 + IVC-64 + negative soundness suite
└── lean4/                          # Standalone Mathlib-free Lean 4.36.0 formalization
    ├── lean-toolchain              # leanprover/lean4:v4.36.0
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── Lean4Yol1.lean
    └── Lean4Yol1/
        ├── MixedEisensteinTower.lean  # Collision-free norm dominance, 451 R1CS & 444 R1CS lower bound
        ├── KaratsubaDivisorELM.lean   # 6-R1CS <-> 10-R1CS divisor equivalence & ELM-6 soundness
        ├── NovaRelaxedR1CS.lean       # General-dimension Relaxed R1CS & K-step IVC induction
        └── AxiomAudit.lean            # Kernel #print axioms check (25 theorems, 0 sorry, 0 custom axioms)
```

## Prerequisites

- **Go** `1.27+` (tested with `go1.27.4` on Apple Silicon `arm64`, 10 CPU cores)
- **Lean 4** `v4.36.0` / `lake` (Mathlib-free; builds from scratch in ~2 seconds)

## Quick Verification

### 1. Build & Verify Lean 4 Formal Proofs (~2 seconds)

```bash
cd lean4
lake build
```

Expected output: clean build with **25 audited theorems**, **0 `sorry`**, and **0 custom axioms** (only standard Lean core axioms `propext`, `Classical.choice`, `Quot.sound`, or empty axiom set for pure computational theorems).

### 2. Build & Run Go / `gnark v0.16.5` Circuits & Benchmarks

Compile check (fast, <5 seconds):

```bash
cd gnark
go build ./...
go test -c . -o /tmp/gnark_artifact.test && rm -f /tmp/gnark_artifact.test
```

Full end-to-end verification & benchmark suite (native `secp256k1` R1CS/SCS counts, BN254 Groth16 vs. Plonk KZG wall-clock benchmarks, `K = 16` and `K = 64` real ECDSA Nova IVC + `O(1)` BN254 Decider, and negative soundness attacks):

```bash
cd gnark
go test -v -timeout 30m ./...
```

## Summary of Reproducible Headline Results

| Metric | Result |
| :--- | :--- |
| Fixed-Base `[d]G = Q` (Mixed $\pi_{37}^{47}\cdot 5^3 + \mu_6$) | **451 R1CS** (`1 <= d < n`) / **455 R1CS** (`0 <= d < n`); **1,199 / 1,207 SCS**; Pigeonhole LB = **444 R1CS** |
| Variable-Base `[k]P = Q` | **1,519** core / **1,877** public 256-bit / **1,981** Zero-Committer ELM R1CS (`3,943 / 5,082 / 5,173` SCS) |
| Single `secp256k1` ECDSA | **2,852** core / **3,888** public 256-bit R1CS (`9,040 / 11,089` SCS; **47.21× / 64.36×** smaller than official `gnark`) |
| BN254 Single ECDSA Speedup (vs. Official `gnark`) | **Groth16:** **37.99×** faster Prove; **Plonk KZG:** **91.67×** faster Prove, **103.26×** less RAM, **60.76×** fewer SCS |
| BN254 Batch ECDSA Speedup | **`M = 4` Plonk KZG:** **65.53×** faster Prove; **`M = 16` Groth16:** **17.89×** faster Prove, **14.1×** less RAM |
| `secp256k1 <-> secq256k1` Nova IVC (`K = 64` real sigs) | **34.24 ms/sig** folding, **5.41 s** end-to-end with `O(1)` Groth16 Decider (**2.00 ms** Verify; **1.52 ms** Plonk KZG) |
| Formal Proofs & Negative Soundness | **25/25** Lean 4.36.0 theorems (**0 `sorry`**); **25/25** adversarial attacks rejected (incl. 37th forged sig in IVC-64) |

---

## Citation

If you use this artifact or build upon these results, please cite:

```bibtex
@misc{subas2026secp256k1zk,
  author       = {Enes Subas},
  title        = {Near-Lower-Bound Arithmetic Circuits for {secp256k1}: 451-{R1CS} Fixed-Base, 91.67x Faster {Plonk KZG ECDSA}, 64-Signature Friendly-Cycle {Nova IVC}, and 25-Theorem {Lean 4} Formalization},
  year         = {2026},
  howpublished = {GitHub Repository and Preprint},
  url          = {https://github.com/enessubass/secp256k1-zk-gnark-ivc}
}
```
