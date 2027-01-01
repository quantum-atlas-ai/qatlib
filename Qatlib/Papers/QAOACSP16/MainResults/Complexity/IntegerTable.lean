/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Restriction
public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Algorithm
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# An integer Fourier transform of a single realized predicate

For an r-bit scope the numerator uses exactly 2ʳ table entries
and each summand is 0, 1 or −1. The only divisions needed for
the phase coefficients are by powers of two.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality

variable {V : Type} [DecidableEq V] (S : Finset V)

/-- Integer form of the CSP sign. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

/-- Contribution of one local address, with a single table lookup. -/
def term (T : Finset V) (q : (S → Bool) → Bool) (y : S → Bool) : ℤ :=
  if q y then ∏ v ∈ T, sign (extend S y v) else 0

/-- Integer total on the local table. It uses no enumeration of V. -/
def numerator (T : Finset V) (q : (S → Bool) → Bool) := ∑ y, term S T q y

/-- No local summand has magnitude greater than one. -/
theorem term_bound (T : Finset V) (q : (S → Bool) → Bool) (y : S → Bool) :
    |term S T q y| ≤ 1 := by
  have he (b) : |sign b| = 1 := by cases b <;> norm_num [sign]
  unfold term
  split
  · rw [Finset.abs_prod]
    simp only [he,Finset.prod_const_one,le_refl]
  · simp

/-- Every intermediate integer total also fits the same magnitude
bound as the whole numerator. -/
theorem partial_bound (T : Finset V) (q : (S → Bool) → Bool)
    (L : Finset (S → Bool)) : |∑ y ∈ L, term S T q y| ≤ (2:ℤ)^S.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun y _ => term_bound S T q y).trans ?_)
  have hc : L.card ≤ 2^S.card := (Finset.card_le_univ L).trans_eq (size S)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

/-- The input supplied to the algorithm is a local Boolean table
for each realized clause. -/
abbrev Tables {m : ℕ} (H : Fin m → Finset V) := ∀ i, (H i → Bool) → Bool

variable {P : Type} [Fintype V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (q : ∀ i, P → (F.scope i → Bool) → Bool)

/-- Evaluate a sampled table at the substring on its scope. -/
def read (i : Fin F.m) (p : P) (x : V → Bool) := q i p (address (F.scope i) x)

/-- The local signed count computes the exact global Fourier coefficient
needed in the preparation Hamiltonian. -/
theorem exact_value (he : Trial.implements F (read F q)) (i : Fin F.m) (p : P)
    {T : Finset V} (ht : T ⊆ F.scope i) :
    (numerator (F.scope i) T (q i p) : ℝ) / 2^(F.scope i).card = Selection.factor F i T p := by
  rw [Selection.factor,projection _ _ (F.pred_scope i p) ht,numerator,Int.cast_sum]
  refine congrArg (· / (2:ℝ)^(F.scope i).card) (Finset.sum_congr rfl fun y _ => ?_)
  have hy : address (F.scope i) (extend (F.scope i) y) = y := by
    funext t
    simp [address,extend,t.property]
  rw [← he,read,hy,term]
  have hs (b) : (sign b : ℝ) = sgn b := by cases b <;> norm_num [sign]
  split
  · rw [Int.cast_prod,one_mul,charFun]
    exact Finset.prod_congr rfl fun _ _ => hs _
  · simp

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table
