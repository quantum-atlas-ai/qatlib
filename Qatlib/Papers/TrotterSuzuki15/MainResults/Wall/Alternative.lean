/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Smooth
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Different physical realizations for one common derivative
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

/-- The alternative extension and the wrapped group are
different as physical maps at the observation time, although
their strong derivatives agree on all common tests. -/
theorem distinct (hd : 0 < δ) (hb : δ < 1/24) :
    smoothReverse clock ≠ left hd clock := by
  intro he
  let w := [right (clock/2),left hd clock,right (clock/2)]
  have hh : ∀ G ∈ w, Factor hd G := by
    intro G hg
    rw [factor_iff]
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · exact ⟨_,.inl rfl⟩
    · exact ⟨_,.inr rfl⟩
    exact ⟨_,.inl rfl⟩
  have hu : δ ≤ 1 := by linarith
  have hx : product w = target clock := by
    unfold w
    rw [← he,smooth_exact]
  have hl := necessary hd hu w hh (norm_one (α := ℂ)) (by
    rw [one_smul,hx,sub_self,norm_zero];norm_num)
  change 1/8 ≤ ((3:ℕ):ℝ)*δ at hl
  norm_num at hl
  linarith

/-- The common algebraic operator domain alone cannot identify
the second active physical group. The two groups differ at the
specified observation time. -/
theorem alternatives (hd : 0 < δ) (hb : δ < 1/24) :
    Realizes (backward δ) (left hd) ∧ Realizes (backward δ) smoothReverse ∧
    left hd ≠ smoothReverse :=
  ⟨left_realizes hd,smooth_realizes δ,fun he => distinct hd hb (congrFun he.symm clock)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
