/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing one variable from a Walsh polynomial

For the fourth moment induction the ambient cube stays fixed.
Averaging over one bit kills every coefficient containing it.
Averaging after multiplying by that bit lowers the degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Bonami

open PredicateFour.CSPModel PredicateFour.Typicality
open TypicalQaoa.QaoaState

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every nonzero Walsh coefficient lies in the given set and
has order at most k. -/
def Within (f : (V → Bool) → ℝ) (S : Finset V) (k : ℕ) : Prop :=
  ∀ T, Walsh.coeff f T ≠ 0 → T ⊆ S ∧ T.card ≤ k

variable (j : V) (f : (V → Bool) → ℝ)

/-- Average over the two settings of the distinguished bit. -/
def evenPart (x : V → Bool) := (f x + f (flipAt j x))/2

/-- Coefficient of the distinguished sign. -/
def oddPart := evenPart j fun x => f x * charFun {j} x

/-- Averaging a Walsh polynomial over j drops exactly the
coefficients containing j. -/
theorem even_coeff (T : Finset V) :
    Walsh.coeff (evenPart j f) T = if j ∈ T then 0 else Walsh.coeff f T := by
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj]
    exact Walsh.ignored hj fun x => by rw [evenPart,evenPart,flipAt_involutive,add_comm]
  rw [ite_eq_right hj]
  have he := sum_flipAt (fun x => f x * charFun T x) j
  simp only [charFun_flipAt,ite_eq_right hj] at he
  simp only [Walsh.coeff,uniformExpect,evenPart,div_mul_eq_mul_div,add_mul,
    ← Finset.sum_div,Finset.sum_add_distrib,he]
  ring

/-- The complementary projection shifts the coefficient index. -/
theorem odd_coeff (T : Finset V) :
    Walsh.coeff (oddPart j f) T =
      if j ∈ T then 0 else Walsh.coeff f (insert j T) := by
  rw [oddPart,even_coeff]
  by_cases hj : j ∈ T
  · simp [hj]
  simp only [ite_eq_right hj,Walsh.coeff,mul_assoc,charFun,Finset.prod_singleton,
    Finset.prod_insert hj]

/-- Explicit value convenient for computing even powers. -/
theorem odd_value (x : V → Bool) :
    oddPart j f x = ((f x - f (flipAt j x))/2) * charFun {j} x := by
  simp only [oddPart,evenPart,charFun_flipAt,Finset.mem_singleton,ite_true]
  ring

/-- The two projected functions depend only on the remaining
variables. The odd part uses one degree less. -/
theorem split {S : Finset V} {k : ℕ} (hf : Within f (insert j S) (k+1)) :
    Within (evenPart j f) S (k+1) ∧ Within (oddPart j f) S k := by
  have inside (T : Finset V) (hj : j ∉ T) (h : T ⊆ insert j S) : T ⊆ S :=
    fun i hi => (Finset.mem_insert.mp (h hi)).resolve_left (by rintro rfl; exact hj hi)
  constructor
  · intro T ht
    rw [even_coeff] at ht
    split at ht
    · exact (ht rfl).elim
    · next hj => exact ⟨inside T hj (hf _ ht).1,(hf _ ht).2⟩
  · intro T ht
    rw [odd_coeff] at ht
    split at ht
    · exact (ht rfl).elim
    · next hj =>
      obtain ⟨hi,hc⟩ := hf _ ht
      rw [Finset.card_insert_of_notMem hj] at hc
      exact ⟨inside T hj ((Finset.subset_insert _ _).trans hi),Nat.le_of_succ_le_succ hc⟩

end Qatlib.Papers.QAOACSP16.MainResults.Bonami
