/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expanding the nested commutators in the given closing family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


variable {J : Type} [Fintype J] {hs : List (Matrix I I ℂ)} {H : J → Matrix I I ℂ}
  {γ : J → J → J → ℝ} {v : Space I} {B t y : ℝ}

/-- Linear action of a list of successive commutators on its seed. -/
def brackets : List (Matrix I I ℂ) → Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ
  | [] => LinearMap.id
  | X::xs => (brackets xs).comp (pfAdPowerLinear X 1)

omit [DecidableEq I] in
/-- The linear action computes the same nested bracket as Eq. (4). -/
theorem brackets_eq (w : List (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    brackets w A = pfNestedCommList (A::w) := by
  induction w generalizing A with
  | nil => rfl
  | cons X xs ih =>
    rw [brackets,LinearMap.comp_apply,ih]
    rfl

omit [DecidableEq I] in
/-- Successive use of the real structure constants controls an
arbitrary real-linear readout of each measured commutator. -/
theorem Relations.bracket_le (h : Relations hs H γ) (hB : RowBound γ B)
    (hB0 : 0 ≤ B) (hy : 0 ≤ y) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Matrix I I ℂ →ₗ[ℝ] E) (hL : ∀ i, ‖L (H i)‖ ≤ y)
    (w : List (Matrix I I ℂ)) (hw : ∀ X ∈ w, X ∈ hs) (i : J) :
    ‖L (brackets w (H i))‖ ≤ B^w.length * y := by
  induction w generalizing i with
  | nil => simpa [brackets] using hL i
  | cons X xs ih =>
    obtain ⟨j,rfl⟩ := h.1 X (hw X List.mem_cons_self)
    have hm : ∀ X ∈ xs, X ∈ hs := fun X hx => hw X (List.mem_cons_of_mem _ hx)
    change ‖L (brackets xs (pfComm (H j) (H i)))‖ ≤ B^(xs.length+1) * y
    rw [h.2,map_sum,map_sum,pow_succ',mul_assoc]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a, |γ j i a| * (B^xs.length*y) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih hm a) (abs_nonneg _)
      _ ≤ B * (B^xs.length*y) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hB j i) (by positivity)

/-- With height measured on all closing directions, β^j y is a
profile for every commutator occurring on the true input trajectory. -/
theorem Relations.profile (h : Relations hs H γ) (hB : RowBound γ B) (hB0 : 0 ≤ B)
    (hH : Height hs H v t y) (hy : 0 ≤ y) :
    Profile hs v t (fun j => B^j*y) := by
  intro s hs' X hx w hw
  obtain ⟨i,rfl⟩ := h.1 X hx
  rw [← brackets_eq]
  exact h.bracket_le hB hB0 hy (onState (orbit hs.sum v s)).toLinearMap (hH s hs') w hw i

/-- The source inequality used immediately before Eq. (13), with
both constants evaluated as maxima of the specified finite family. -/
theorem Relations.beta_le [Nonempty J] (h : Relations hs H γ)
    (v : Space I) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    beta hs v t j ≤ (rowMax γ)^j * heightMax hs H v t := by
  have hB := rowMax_nn γ
  have hy := heightMax_nn hs H v ht
  exact (h.profile (rowMax_bound γ) hB (heightMax_bound hs H v t) hy).beta_le j
    (mul_nonneg (pow_nonneg hB _) hy)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
