/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Quadratics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absolute row sums for structure constants of real quadratic combinations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- A real coefficient row representing X in the indicated
family with a certified bound for the sum of absolute values. -/
def Row (H : J → Operator D) (X : Operator D) (r : ℝ) :=
  ∃ v, decode H v = X ∧ ∑ i, |v i| ≤ r

variable {X Y : Operator D} {a b : ℝ}

/-- An individual family element has a row of norm one. -/
theorem unit_row (H : J → Operator D) (i : J) : Row H (H i) 1 := by
  classical
  exact ⟨Pi.single i 1,decode_single H i,by simp [Pi.single_apply,apply_ite abs]⟩

/-- A looser upper bound preserves a row certificate. -/
theorem Row.mono (h : Row H X a) (hab : a ≤ b) : Row H X b := by
  obtain ⟨v,he,hv⟩ := h
  exact ⟨v,he,hv.trans hab⟩

/-- Scaling an operator scales its row cost by the absolute
value of the real coefficient. -/
theorem Row.smul (h : Row H X a) (r : ℝ) : Row H (r • X) (|r| * a) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨r • v,map_smul _ _ _,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

/-- Adding two rows accounts for possible collisions of their
support by the triangle inequality. -/
theorem Row.add (h : Row H X a) (k : Row H Y b) : Row H (X+Y) (a+b) := by
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨w,rfl,hw⟩ := k
  refine ⟨v+w,map_add _ _ _,?_⟩
  refine le_trans (Finset.sum_le_sum fun i _ => abs_add_le (v i) (w i)) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add hv hw

/-- Taking finite real linear combinations of a uniformly
bounded family of rows uses only the total absolute coefficient. -/
theorem rows_sum {I : Type} [Fintype I] {F : I → Operator D} {v : I → ℝ}
    (h : ∀ i, Row H (F i) a) (ha : 0 ≤ a) (hv : ∑ i, |v i| ≤ b) :
    Row H (∑ i, v i • F i) (b*a) := by
  have part (s : Finset I) : Row H (∑ i ∈ s, v i • F i) ((∑ i ∈ s, |v i|)*a) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_mul]
      exact ((h i).smul (v i)).add ih
  exact (part Finset.univ).mono (mul_le_mul_of_nonneg_right hv ha)

/-- A pairing estimate for the entire row under a common
vector-dependent bound on the represented family. -/
theorem Row.apply_le (h : Row H X a) (v : D) (hb : 0 ≤ b)
    (hv : ∀ i, ‖H i v‖ ≤ b) : ‖X v‖ ≤ a*b := by
  obtain ⟨w,rfl,hw⟩ := h
  rw [decode_apply,LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [LinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
