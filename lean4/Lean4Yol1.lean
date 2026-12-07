/-
  Lean4Yol1.lean

  Root module for Yol 1 (ZK-SNARK Teknik Tavani) — Machine-Checked Lean 4 (v4.36.0)
  Zero-Sorry, Zero-Custom-Axiom Soundness Formalization:
    1. MixedEisensteinTower: Mixed Eisenstein pi_37^47 * 5^3 + mu_6 tower representation,
       collision-free norm dominance (451-R1CS zero-exception soundness), and unconditional
       444-R1CS pigeonhole information-theoretic lower bound.
    2. KaratsubaDivisorELM: 3-multiplication Karatsuba + shared (x0^3 + b) factoring
       principal-divisor log-derivative equivalence (1,519-R1CS core algebraic identity)
       and 6-R1CS ELM double-and-add algebraic correctness.
    3. NovaRelaxedR1CS: General-dimension Relaxed-R1CS Nova folding homomorphism,
       strict-instance cross-term specialization, modular F_p/F_n preservation, and
       arbitrary K-step IVC inductive soundness (covering K = 16 and K = 64).
    4. AxiomAudit: Kernel verification via `#print axioms` confirming ZERO `sorry` and
       ZERO custom axioms.
-/

import Lean4Yol1.MixedEisensteinTower
import Lean4Yol1.KaratsubaDivisorELM
import Lean4Yol1.NovaRelaxedR1CS
import Lean4Yol1.AxiomAudit
