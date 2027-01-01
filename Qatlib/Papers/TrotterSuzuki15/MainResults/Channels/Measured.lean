/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Response
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The literal maximum height of the fixed input
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- All generator measurements on the exact orbit of the fixed
state, defined by derivatives of the physical groups themselves. -/
def observed (m : ℕ) : Set ℝ :=
  {d | ∃ (i : Fin 3), i.val < m ∧ ∃ s ∈ Icc 0 clock,
    ∃ v : Space, Moves (physical i) (evolution s mixture) v ∧ d = ‖v‖}

/-- The derivative is unique, so this is a finite union of
continuous images of a bounded closed interval. -/
theorem observed_eq (m : ℕ) :
    observed m = ⋃ i ∈ {i : Fin 3 | i.val < m}, (fun s => ‖response i s‖) '' Icc 0 clock := by
  ext d
  constructor
  · rintro ⟨i,hi,s,hs,v,hv,rfl⟩
    have he := HasDerivAt.unique (mixture_moves i s) hv
    exact mem_iUnion₂.mpr ⟨i,hi,s,hs,congrArg norm he⟩
  intro h
  obtain ⟨i,hi,s,hs,he⟩ := mem_iUnion₂.mp h
  exact ⟨i,hi,s,hs,_,mixture_moves i s,he.symm⟩

/-- Compactness of the measured set for either index range. -/
theorem observed_compact (m : ℕ) : IsCompact (observed m) := by
  rw [observed_eq]
  apply (Set.toFinite _).isCompact_biUnion
  intro i _
  exact isCompact_Icc.image (norm_continuous i)

/-- Height evaluated with a fixed index range and no
dependence on precision or formula order. -/
def fixedHeight (m : ℕ) := sSup (observed m)

/-- The active direction at time zero has positive norm.
It suffices to look at its zeroth component. -/
theorem start_pos : 0 < ‖response 0 0‖ := by
  refine lt_of_lt_of_le ?_ (lp.norm_apply_le_norm (by norm_num) (response 0 0) 0)
  rw [response_eval,orbit_zero,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (amplitude_range 0).1.le]
  apply mul_pos (amplitude_range 0).1
  change 0 < ‖((Gauge.diff (initial (pos 0) (small 0)).val) : Ambient)‖
  rw [UniformSpace.Completion.norm_coe]
  exact lt_of_lt_of_le (div_pos speed_pos (mul_pos (by norm_num) (pos 0)))
    (derivative_cost (pos 0) (small 0)).1

/-- The height is positive and attained by an actual generator
at one of the specified times, under either height convention. -/
theorem max_observed (hm : 0 < m) :
    0 < fixedHeight m ∧ IsGreatest (observed m) (fixedHeight m) := by
  have h0 : ‖response 0 0‖ ∈ observed m :=
    ⟨0,hm,0,⟨le_rfl,by linarith [clock_range.1]⟩,_,mixture_moves _ _,rfl⟩
  have hc := observed_compact m
  exact ⟨start_pos.trans_le (le_csSup hc.bddAbove h0),
    hc.sSup_mem ⟨_,h0⟩,fun _ hx => le_csSup hc.bddAbove hx⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
