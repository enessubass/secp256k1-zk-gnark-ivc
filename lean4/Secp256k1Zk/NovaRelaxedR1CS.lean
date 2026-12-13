/-
  Secp256k1Zk/NovaRelaxedR1CS.lean

  Zero-sorry machine-checked formalization of Theorem (c):
    Relaxed R1CS Nova Folding Homomorphism Theorem (General Dimension m x n),
    covering:
      1. Exact linearity of matrix-vector product M * (Z1 + r * Z2) = M*Z1 + r*(M*Z2).
      2. General Relaxed R1CS Folding Homomorphism:
           (A Z1) o (B Z1) = u1 (C Z1) + E1  ∧  (A Z2) o (B Z2) = u2 (C Z2) + E2
         ==>
           (A Z) o (B Z) = u (C Z) + E
         with Z = Z1 + r*Z2, u = u1 + r*u2, E = E1 + r*T + r^2*E2,
         and T = (A Z1) o (B Z2) + (A Z2) o (B Z1) - u1*(C Z2) - u2*(C Z1).
      3. Strict-Instance Specialization (u2 = 1, E2 = 0): E_fold = E1 + r*T
         (exact equation verified inside our secp256k1 <-> secq256k1 IVC circuits).
      4. Modular Preservation over any prime field F_p (e.g. secp256k1 F_p and F_n).
      5. Arbitrary K-step IVC Folding Chain Induction Theorem (specializing to K = 16 and K = 64).
-/

namespace Secp256k1Zk

/-- Dot product over `Fin n → Int`, defined recursively on `n` for clean, Mathlib-free induction. -/
def dot : {n : Nat} → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | _ + 1, a, b => a 0 * b 0 + dot (fun i => a i.succ) (fun i => b i.succ)

/-- Vector linear combination: (v1 + r • v2) i = v1 i + r * v2 i. -/
def vecFold {n : Nat} (v1 v2 : Fin n → Int) (r : Int) : Fin n → Int :=
  fun i => v1 i + r * v2 i

/-- Error vector folding: (E1 + r • T + r^2 • E2) i = E1 i + r * T i + r * r * E2 i. -/
def errFold {m : Nat} (E1 T E2 : Fin m → Int) (r : Int) : Fin m → Int :=
  fun i => E1 i + r * T i + r * r * E2 i

/-- Matrix-vector product (M Z)_i = dot (M i) Z. -/
def matVec {m n : Nat} (M : Fin m → Fin n → Int) (Z : Fin n → Int) : Fin m → Int :=
  fun i => dot (M i) Z

/-- Exact linearity of dot product in the second argument for ALL dimensions n. -/
theorem dot_vecFold : ∀ {n : Nat} (a v1 v2 : Fin n → Int) (r : Int),
    dot a (vecFold v1 v2 r) = dot a v1 + r * dot a v2
  | 0, _, _, _, _ => by
    simp [dot]
  | n + 1, a, v1, v2, r => by
    simp only [dot, vecFold]
    have ih := dot_vecFold (fun i => a i.succ) (fun i => v1 i.succ) (fun i => v2 i.succ) r
    change a 0 * (v1 0 + r * v2 0) + dot (fun i => a i.succ) (vecFold (fun i => v1 i.succ) (fun i => v2 i.succ) r) =
           a 0 * v1 0 + dot (fun i => a i.succ) (fun i => v1 i.succ) +
           r * (a 0 * v2 0 + dot (fun i => a i.succ) (fun i => v2 i.succ))
    rw [ih]
    grind

/-- Exact linearity of matrix-vector multiplication: M (Z1 + r*Z2) = M Z1 + r*(M Z2). -/
theorem matVec_vecFold {m n : Nat} (M : Fin m → Fin n → Int) (Z1 Z2 : Fin n → Int) (r : Int) (i : Fin m) :
    matVec M (vecFold Z1 Z2 r) i = matVec M Z1 i + r * matVec M Z2 i :=
  dot_vecFold (M i) Z1 Z2 r

/-- Relaxed R1CS satisfaction predicate: (A Z) o (B Z) = u * (C Z) + E. -/
def SatisfiesRelaxedR1CS {m n : Nat}
    (A B C : Fin m → Fin n → Int)
    (Z : Fin n → Int) (u : Int) (E : Fin m → Int) : Prop :=
  ∀ i : Fin m, matVec A Z i * matVec B Z i = u * matVec C Z i + E i

/-- Strict (unrelaxed) R1CS satisfaction predicate: (A Z) o (B Z) = C Z (u = 1, E = 0). -/
def SatisfiesStrictR1CS {m n : Nat}
    (A B C : Fin m → Fin n → Int)
    (Z : Fin n → Int) : Prop :=
  ∀ i : Fin m, matVec A Z i * matVec B Z i = matVec C Z i

/-- Exact Nova cross-term vector:
    T = (A Z1) o (B Z2) + (A Z2) o (B Z1) - u1 * (C Z2) - u2 * (C Z1). -/
def crossTerm {m n : Nat}
    (A B C : Fin m → Fin n → Int)
    (Z1 Z2 : Fin n → Int) (u1 u2 : Int) : Fin m → Int :=
  fun i =>
    matVec A Z1 i * matVec B Z2 i +
    matVec A Z2 i * matVec B Z1 i -
    u1 * matVec C Z2 i -
    u2 * matVec C Z1 i

/-- THEOREM (c.1) — General Relaxed R1CS Nova Folding Homomorphism Theorem:
    For ANY dimensions m, n, ANY R1CS matrices A, B, C, ANY two satisfied Relaxed R1CS
    instances (Z1, u1, E1) and (Z2, u2, E2), and ANY folding challenge r:
    the folded instance (Z1 + r*Z2, u1 + r*u2, E1 + r*T + r^2*E2) satisfies Relaxed R1CS! -/
theorem nova_relaxed_r1cs_folding_homomorphism {m n : Nat}
    (A B C : Fin m → Fin n → Int)
    (Z1 Z2 : Fin n → Int) (u1 u2 r : Int) (E1 E2 : Fin m → Int)
    (h1 : SatisfiesRelaxedR1CS A B C Z1 u1 E1)
    (h2 : SatisfiesRelaxedR1CS A B C Z2 u2 E2) :
    SatisfiesRelaxedR1CS A B C
      (vecFold Z1 Z2 r)
      (u1 + r * u2)
      (errFold E1 (crossTerm A B C Z1 Z2 u1 u2) E2 r) := by
  intro i
  have hA := matVec_vecFold A Z1 Z2 r i
  have hB := matVec_vecFold B Z1 Z2 r i
  have hC := matVec_vecFold C Z1 Z2 r i
  have hi1 := h1 i
  have hi2 := h2 i
  rw [hA, hB, hC]
  unfold errFold crossTerm
  grind

/-- THEOREM (c.2) — Strict-Instance Nova Folding Specialization (u2 = 1, E2 = 0):
    When folding a running accumulator (Z1, u1, E1) with a fresh strict R1CS step (Z2, 1, 0),
    the folded error vector simplifies to E_fold = E1 + r * T (zero r^2 term!). -/
theorem nova_folding_strict_instance {m n : Nat}
    (A B C : Fin m → Fin n → Int)
    (Z1 Z2 : Fin n → Int) (u1 r : Int) (E1 : Fin m → Int)
    (h1 : SatisfiesRelaxedR1CS A B C Z1 u1 E1)
    (h2 : SatisfiesStrictR1CS A B C Z2) :
    SatisfiesRelaxedR1CS A B C
      (vecFold Z1 Z2 r)
      (u1 + r)
      (vecFold E1 (crossTerm A B C Z1 Z2 u1 1) r) := by
  have h2rel : SatisfiesRelaxedR1CS A B C Z2 1 (fun _ => 0) := by
    intro i
    have hi := h2 i
    dsimp only
    omega
  have hfold := nova_relaxed_r1cs_folding_homomorphism A B C Z1 Z2 u1 1 r E1 (fun _ => 0) h1 h2rel
  intro i
  have hi := hfold i
  dsimp only [errFold] at hi
  dsimp only [vecFold]
  rw [Int.mul_one, Int.mul_zero, Int.add_zero] at hi
  exact hi

/-- Modular Relaxed R1CS satisfaction modulo any modulus p (applies to F_p and F_n on the
    secp256k1 <-> secq256k1 amicable cycle). -/
def SatisfiesRelaxedR1CSMod {m n : Nat} (p : Int)
    (A B C : Fin m → Fin n → Int)
    (Z : Fin n → Int) (u : Int) (E : Fin m → Int) : Prop :=
  ∀ i : Fin m, ∃ q : Int, matVec A Z i * matVec B Z i - (u * matVec C Z i + E i) = q * p

/-- THEOREM (c.3) — Modular Field Nova Folding Homomorphism (over F_p and F_n):
    Relaxed R1CS folding preserves exact congruence modulo ANY prime p! -/
theorem nova_relaxed_r1cs_folding_mod {m n : Nat} (p : Int)
    (A B C : Fin m → Fin n → Int)
    (Z1 Z2 : Fin n → Int) (u1 u2 r : Int) (E1 E2 : Fin m → Int)
    (h1 : SatisfiesRelaxedR1CSMod p A B C Z1 u1 E1)
    (h2 : SatisfiesRelaxedR1CSMod p A B C Z2 u2 E2) :
    SatisfiesRelaxedR1CSMod p A B C
      (vecFold Z1 Z2 r)
      (u1 + r * u2)
      (errFold E1 (crossTerm A B C Z1 Z2 u1 u2) E2 r) := by
  intro i
  obtain ⟨q1, hq1⟩ := h1 i
  obtain ⟨q2, hq2⟩ := h2 i
  have hA := matVec_vecFold A Z1 Z2 r i
  have hB := matVec_vecFold B Z1 Z2 r i
  have hC := matVec_vecFold C Z1 Z2 r i
  refine ⟨q1 + r * r * q2, ?_⟩
  rw [hA, hB, hC]
  unfold errFold crossTerm
  grind

/-! ### 4. Arbitrary K-Step Nova IVC Chain Induction (Covering K = 16 and K = 64!) -/

structure NovaAcc (m n : Nat) where
  Z : Fin n → Int
  u : Int
  E : Fin m → Int

def novaStep {m n : Nat} (A B C : Fin m → Fin n → Int)
    (acc : NovaAcc m n) (Z_fresh : Fin n → Int) (r : Int) : NovaAcc m n :=
  { Z := vecFold acc.Z Z_fresh r
  , u := acc.u + r
  , E := vecFold acc.E (crossTerm A B C acc.Z Z_fresh acc.u 1) r }

def novaFoldChain {m n : Nat} (A B C : Fin m → Fin n → Int)
    (init : NovaAcc m n) : List ((Fin n → Int) × Int) → NovaAcc m n
  | [] => init
  | (Z_fresh, r) :: rest => novaFoldChain A B C (novaStep A B C init Z_fresh r) rest

/-- THEOREM (c.4) — Arbitrary K-Step IVC Chain Soundness (applies to K = 16, K = 64, and all K):
    Starting from any valid Relaxed R1CS accumulator and folding K fresh strict R1CS
    instances (with arbitrary verifier challenges r_1, ..., r_K), the final accumulator
    after K steps unconditionally satisfies the Relaxed R1CS equation! -/
theorem nova_k_step_ivc_chain_soundness {m n : Nat}
    (A B C : Fin m → Fin n → Int)
    (steps : List ((Fin n → Int) × Int)) :
    ∀ (init : NovaAcc m n),
      SatisfiesRelaxedR1CS A B C init.Z init.u init.E →
      (∀ s ∈ steps, SatisfiesStrictR1CS A B C s.1) →
      let fin := novaFoldChain A B C init steps
      SatisfiesRelaxedR1CS A B C fin.Z fin.u fin.E := by
  induction steps with
  | nil =>
    intro init hinit _
    exact hinit
  | cons hd tl ih =>
    intro init hinit hall
    have hhd : SatisfiesStrictR1CS A B C hd.1 := hall hd (by simp)
    have hnext : SatisfiesRelaxedR1CS A B C
        (novaStep A B C init hd.1 hd.2).Z
        (novaStep A B C init hd.1 hd.2).u
        (novaStep A B C init hd.1 hd.2).E :=
      nova_folding_strict_instance A B C init.Z hd.1 init.u hd.2 init.E hinit hhd
    have htl : ∀ s ∈ tl, SatisfiesStrictR1CS A B C s.1 :=
      fun s hs => hall s (by simp [hs])
    exact ih (novaStep A B C init hd.1 hd.2) hnext htl

end Secp256k1Zk
