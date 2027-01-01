/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Symbols
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite arithmetic representation of the ranking objective

The procedure receives only the integer grid record, a list of
supports, a sign and an exponent per term. The actual real weight
and its distribution are absent from the ranking input.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic

open PredicateFour.CSPFamily Pauli

/-- A sign and a power of the tetrahedral attenuation for every term. -/
structure Pattern (m : ℕ) where
  /-- True denotes a positive monomial sign. -/
  orientation : Fin m → Bool
  /-- Number of attenuation factors. -/
  degree : Fin m → ℕ

variable {V : Type} {m K N : ℕ} {B : ℝ} (p : Pattern m)

/-- The scale in the true objective is represented by the pattern. -/
def describes (K : ℕ) (A : Terms V m) : Prop :=
  ∀ i, p.degree i ≤ K ∧ A.scale i = sgn (p.orientation i) * radius ^ p.degree i

/-- Integer pair assigned to one observed string. -/
def score (K : ℕ) (H : Fin m → Finset V) (z : Fin m → Fin (N+1))
    (x : V → Bool) : Pair :=
  ∑ i, symbol (H i) (p.orientation i) (p.degree i) K (z i) x

private theorem value_sum (f : Fin m → Pair) :
    value (∑ i, f i) = ∑ i, value (f i) := by
  simp only [value,Prod.fst_sum,Prod.snd_sum,Int.cast_sum,Finset.sum_add_distrib,Finset.sum_mul]

/-- The interpreted pair has the same positive scaling factor on
all strings in the measurement record. -/
theorem score_eq {A : Terms V m} (hp : describes p K A) (hB : 0 < B) (hN : 0 < N)
    (z : Fin m → Fin (N+1)) (x : V → Bool) :
    value (score p K A.support z x) = (3^K * (N:ℝ)/B) * A.grid B z x := by
  rw [score,value_sum,Terms.grid,Terms.value,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(hp i).2,symbol_eq _ _ (hp i).1 hB hN]

/-- A uniform magnitude bound for every intermediate score. -/
theorem subtotal_bound (hd : ∀ i, p.degree i ≤ K) (H : Fin m → Finset V)
    (z : Fin m → Fin (N+1)) (x : V → Bool) (S : Finset (Fin m)) :
    let v := ∑ i ∈ S, symbol (H i) (p.orientation i) (p.degree i) K (z i) x
    |v.1| ≤ (m:ℤ)*(3^K*N) ∧ |v.2| ≤ (m:ℤ)*(3^K*N) := by
  have hu (f : Fin m → ℤ) (hf : ∀ i, |f i| ≤ 3^K*(N:ℤ)) :
      |∑ i ∈ S, f i| ≤ (m:ℤ)*(3^K*N) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hf i).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have h : S.card ≤ m := by simpa using Finset.card_le_univ S
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  dsimp only
  rw [Prod.fst_sum,Prod.snd_sum]
  exact ⟨hu _ (fun i => (symbol_bound _ _ (hd i) _ _).1),
    hu _ (fun i => (symbol_bound _ _ (hd i) _ _).2)⟩

/-- The integer-only comparison is exact at any two assignments. -/
theorem compare {A : Terms V m} (hp : describes p K A) (hB : 0 < B) (hN : 0 < N)
    (z : Fin m → Fin (N+1)) (x y : V → Bool) :
    le (score p K A.support z x) (score p K A.support z y) = true ↔
      A.grid B z x ≤ A.grid B z y := by
  rw [le_iff,score_eq p hp hB hN,score_eq p hp hB hN,mul_le_mul_iff_right₀ (by positivity)]

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic
