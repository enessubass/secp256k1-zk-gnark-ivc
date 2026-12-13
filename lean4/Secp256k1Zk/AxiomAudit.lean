/-
  Secp256k1Zk/AxiomAudit.lean

  Kernel axiom verification for all Yol 1 theorems: confirms ZERO `sorry`
  (`sorryAx` MUST NOT appear) and ZERO custom axioms!
-/

import Secp256k1Zk.MixedEisensteinTower
import Secp256k1Zk.KaratsubaDivisorELM
import Secp256k1Zk.NovaRelaxedR1CS

-- Theorem (a): Mixed Eisenstein pi_37^47 * 5^3 + mu_6 Tower & 444-R1CS Pigeonhole Bound
#print axioms Secp256k1Zk.ZOmega.norm_mul
#print axioms Secp256k1Zk.ZOmega.collision_free_of_norm_lt
#print axioms Secp256k1Zk.radix5_digits_complete_nonzero_residues
#print axioms Secp256k1Zk.pi37_digits_complete_nonzero_residues
#print axioms Secp256k1Zk.radix5_prefix_collision_free_and_bound
#print axioms Secp256k1Zk.pi37_tower_step_collision_free_and_preserve
#print axioms Secp256k1Zk.pi37_tower_fold_invariant
#print axioms Secp256k1Zk.mixed_tower_hi_collision_free
#print axioms Secp256k1Zk.mixed_tower_global_nowrap_secp256k1
#print axioms Secp256k1Zk.mixed_pi37_radix5_r1cs_exact
#print axioms Secp256k1Zk.leaf_efficiency_optimal_at_m3
#print axioms Secp256k1Zk.pigeonhole_r1cs_lower_bound_444

-- Theorem (b): 3-Mul Karatsuba + Shared (x0^3 + b) ELM Principal-Divisor Equivalence
#print axioms Secp256k1Zk.karatsuba_cross_identity
#print axioms Secp256k1Zk.divisor_log_deriv_opt_iff_orig
#print axioms Secp256k1Zk.divisor_log_deriv_opt_iff_orig_mod
#print axioms Secp256k1Zk.divisor_opt_implies_curve_log_deriv
#print axioms Secp256k1Zk.curve_log_deriv_both_signs_implies_divisor_opt
#print axioms Secp256k1Zk.elm6_slope_and_on_curve
#print axioms Secp256k1Zk.karatsuba_elm_r1cs_savings_audit

-- Theorem (c): Relaxed R1CS Nova Folding Homomorphism & K-Step IVC Chain Soundness
#print axioms Secp256k1Zk.dot_vecFold
#print axioms Secp256k1Zk.matVec_vecFold
#print axioms Secp256k1Zk.nova_relaxed_r1cs_folding_homomorphism
#print axioms Secp256k1Zk.nova_folding_strict_instance
#print axioms Secp256k1Zk.nova_relaxed_r1cs_folding_mod
#print axioms Secp256k1Zk.nova_k_step_ivc_chain_soundness
