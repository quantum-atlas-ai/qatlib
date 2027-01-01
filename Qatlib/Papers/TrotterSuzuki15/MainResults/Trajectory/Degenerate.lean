/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Segments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The commuting case, zero duration and the role of rounding
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


open SourceTermCount

/-- At zero structure scale the bare ceiling in (14) vanishes. A
positive segment count must be supplied separately in this case. -/
theorem zero_scale (p : ℕ) (L y t ε : ℝ) : sourceSegments p L 0 y t ε = 0 := by
  simp [sourceSegments,sourceSegmentReal]

/-- Even for nonzero generators, a zero row bound yields exact
simulation with just one block. This does not require the input
operators themselves to vanish. -/
theorem Relations.commuting {J : Type} [Fintype J] [Nonempty J] {hs : List (Matrix I I ℂ)}
    {H : J → Matrix I I ℂ} {γ : J → J → J → ℝ} (h : Relations hs H γ)
    (hB : rowMax γ = 0) (v : Space I) {t : ℝ} (ht : 0 ≤ t)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (k : ℕ) :
    Simulates hs v k 1 t 0 := by
  have h0 : RowBound γ 0 := hB ▸ rowMax_bound γ
  refine series_criterion hs v k hskew ht (by norm_num) ?_
  have hh := h.budget_le h0 le_rfl (heightMax_bound hs H v t) (heightMax_nn hs H v ht)
    ht (2*hs.length*5^k) (2*(k+1)) 1 (by norm_num [ratio])
  simpa [ratio] using hh

/-- At zero duration one positive segment is exact independently of
the size of the Lie closure. -/
theorem zero_duration (hs : List (Matrix I I ℂ)) (v : Space I)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (k : ℕ) :
    Simulates hs v k 1 0 0 := by
  apply series_criterion hs v k hskew le_rfl (by norm_num)
  simp [budget_eq]

/-- A scalar obstruction to uniformly removing the rounding term.
Here p=L=y=t=ε=1. Thus ε ≤ y t alone never supplies an absolute
multiplicative constant for the length computed from (14) as B varies.
This is a statement about the chosen length. It gives no lower bound on
the number of exponentials in an arbitrary implementation. -/
theorem rounding_obstruction (C : ℝ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ sourceSegmentReal 1 1 B 1 1 1 < 1 ∧
      C * eq5Bound 1 1 B 1 1 1 < sourceNumTerms 1 1 B 1 1 1 := by
  let B := 1/(500*(C+1))
  have hb : 0 < B := by unfold B; positivity
  have hR : sourceSegmentReal 1 1 B 1 1 1 = 125*B := by
    norm_num [sourceSegmentReal]
  have hr : sourceSegmentReal 1 1 B 1 1 1 < 1 := by
    rw [hR]
    unfold B
    field_simp
    linarith
  have hcount : sourceSegments 1 1 B 1 1 1 = 1 := by
    refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.ceil_pos.mpr ?_)
    · simpa using hr.le
    rw [hR]
    positivity
  refine ⟨B,hb,hr,?_⟩
  rw [sourceNumTerms,hcount]
  norm_num [sourceMacroCount,eq5Bound,B]
  field_simp
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
