/-
  Lean4Yol1/AxiomAudit.lean

  Kernel axiom verification for all Yol 1 theorems: confirms ZERO `sorry`
  (`sorryAx` MUST NOT appear) and ZERO custom axioms!
-/

import Lean4Yol1.MixedEisensteinTower
import Lean4Yol1.KaratsubaDivisorELM
import Lean4Yol1.NovaRelaxedR1CS

-- Theorem (a): Mixed Eisenstein pi_37^47 * 5^3 + mu_6 Tower & 444-R1CS Pigeonhole Bound
#print axioms Lean4Yol1.ZOmega.norm_mul
#print axioms Lean4Yol1.ZOmega.collision_free_of_norm_lt
#print axioms Lean4Yol1.radix5_digits_complete_nonzero_residues
#print axioms Lean4Yol1.pi37_digits_complete_nonzero_residues
#print axioms Lean4Yol1.radix5_prefix_collision_free_and_bound
#print axioms Lean4Yol1.pi37_tower_step_collision_free_and_preserve
#print axioms Lean4Yol1.pi37_tower_fold_invariant
#print axioms Lean4Yol1.mixed_tower_hi_collision_free
#print axioms Lean4Yol1.mixed_tower_global_nowrap_secp256k1
#print axioms Lean4Yol1.mixed_pi37_radix5_r1cs_exact
#print axioms Lean4Yol1.leaf_efficiency_optimal_at_m3
#print axioms Lean4Yol1.pigeonhole_r1cs_lower_bound_444

-- Theorem (b): 3-Mul Karatsuba + Shared (x0^3 + b) ELM Principal-Divisor Equivalence
#print axioms Lean4Yol1.karatsuba_cross_identity
#print axioms Lean4Yol1.divisor_log_deriv_opt_iff_orig
#print axioms Lean4Yol1.divisor_log_deriv_opt_iff_orig_mod
#print axioms Lean4Yol1.divisor_opt_implies_curve_log_deriv
#print axioms Lean4Yol1.curve_log_deriv_both_signs_implies_divisor_opt
#print axioms Lean4Yol1.elm6_slope_and_on_curve
#print axioms Lean4Yol1.karatsuba_elm_r1cs_savings_audit

-- Theorem (c): Relaxed R1CS Nova Folding Homomorphism & K-Step IVC Chain Soundness
#print axioms Lean4Yol1.dot_vecFold
#print axioms Lean4Yol1.matVec_vecFold
#print axioms Lean4Yol1.nova_relaxed_r1cs_folding_homomorphism
#print axioms Lean4Yol1.nova_folding_strict_instance
#print axioms Lean4Yol1.nova_relaxed_r1cs_folding_mod
#print axioms Lean4Yol1.nova_k_step_ivc_chain_soundness
