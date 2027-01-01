/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Heights
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.MeasureJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of each measured bracket by the real structure rows
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

variable {J : Type} [Fintype J]
  {hs : List (Flow D)} {X : Flow D} {H : J → Operator D}
  {γ : J → J → J → ℝ} {B y t : ℝ}


/-- A whole sequence of outer brackets as a real-linear
transformation of its initial seed. -/
def brackets : List (Flow D) → Module.End ℝ (Operator D)
  | [] => LinearMap.id
  | g::xs => (brackets xs).comp (ad g.gen)

/-- The real-linear transformation agrees with the nested bracket
in the trajectory profile. -/
theorem brackets_eq (w : List (Flow D)) (Y : Operator D) :
    brackets w Y = nested Y w := by
  induction w generalizing Y with
  | nil => rfl
  | cons g xs ih => rw [brackets,LinearMap.comp_apply,ih]; rfl

/-- The real structure rows bound the action of any length-j
nested bracket by the j-th power of their norm bound times the
pointwise closing-family height. -/
theorem Represents.bracket_bound (h : Represents hs X H γ) (hr : RowBound γ B)
    (hb : 0 ≤ B) (hy : 0 ≤ y) (v : D) (hv : ∀ i, ‖H i v‖ ≤ y)
    (w : List (Flow D)) (hw : ∀ g ∈ w, g ∈ hs) (i : J) :
    ‖brackets w (H i) v‖ ≤ B^w.length*y := by
  induction w generalizing i with
  | nil => simpa [brackets] using hv i
  | cons g xs ih =>
    obtain ⟨j,hj⟩ := h.active g (hw g List.mem_cons_self)
    have hm (f) (hf : f ∈ xs) := hw f (List.mem_cons_of_mem _ hf)
    rw [brackets,LinearMap.comp_apply,hj,h.relation,map_sum,LinearMap.sum_apply,
      List.length_cons,pow_succ',mul_assoc]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a, |γ j i a| * (B^xs.length*y) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [map_smul,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih hm a) (abs_nonneg _)
      _ ≤ B * (B^xs.length*y) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hr j i) (by positivity)

/-- The pointwise profile estimate applies to exact or displaced
inputs, with their own heights. -/
theorem Represents.measured (h : Represents hs X H γ) (hr : RowBound γ B)
    (hb : 0 ≤ B) (hy : 0 ≤ y) (v : D) (hv : ∀ i, ‖H i v‖ ≤ y) :
    Measured hs v (fun j => B^j*y) := by
  intro g hg w hw
  obtain ⟨i,hi⟩ := h.active g hg
  rw [hi,← brackets_eq]
  exact h.bracket_bound hr hb hy v hv w hw i

/-- The intermediate bound preceding (13) with the maximum over
the whole closing family. This argument applies without assuming
boundedness of any generator on the ambient Hilbert space. -/
theorem Represents.maximum_bound (h : Represents hs X H γ) (hl : 0 < hs.length)
    (v : D) (ht : 0 ≤ t) (hr : RowBound γ B) (hb : 0 ≤ B)
    (hh : ∀ a ∈ Icc 0 t, ∀ i, ‖H i (X.act a v)‖ ≤ y) (hy : 0 ≤ y)
    (j : ℕ) : maximum hs X v t j ≤ B^j*y := by
  obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (h.exact.attained hl v ht j)
  obtain ⟨w,⟨hl',hw⟩,s,hs',he⟩ := mem_iUnion₂.mp hg'
  rw [← he,← hl']
  exact h.measured hr hb hy _ (hh s hs') g hg w hw

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
