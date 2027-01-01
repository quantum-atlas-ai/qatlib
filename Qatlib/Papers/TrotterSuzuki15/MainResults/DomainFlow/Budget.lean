/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Entire
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical list at the original rounded budget in any regular finite Lie representation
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


open SourceTermCount

/-- Both error inequalities and the paid list length are stated
for the very same ceiling in Eq. (14), including convergence. -/
def Accounted (hs : List (Flow D)) (X : Flow D) (v : D) (k : ℕ) (B y t ε : ℝ) : Prop :=
  let r := sourceSegments (k+1) hs.length B y t ε
  let b := maximum hs X v t
  0 < r ∧
    Converges (2*(k+1)) (2*hs.length*5^k) r t b ∧
    budget (2*(k+1)) (2*hs.length*5^k) r t b ≤ ε ∧
    Simulates hs X v k r t ε ∧
    ((repeatBlock (block hs k) r).length : ℝ) = sourceNumTerms (k+1) hs.length B y t ε

variable [Nonempty J] {ε : ℝ} {v : D}

/-- The physical product in a regular representation with supplied
row and height bounds meets (4) at the actual count in (14). -/
theorem Represents.accounted (h : Represents hs X H γ)
    (hB : RowBound γ B) (hB0 : 0 < B)
    (hh : ∀ a ∈ Icc 0 t, ∀ i, ‖H i (X.act a v)‖ ≤ y) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hl : 0 < hs.length) (k : ℕ) (hε : 0 < ε) (hyt : ε ≤ y*t) :
    Accounted hs X v k B y t ε := by
  let r := sourceSegments (k+1) hs.length B y t ε
  have hr : 0 < r := segments_pos _ (by exact_mod_cast hl) hB0 hy ht hε hyt
  have ht' : 0 < t := pos_of_mul_pos_right (hε.trans_le hyt) hy
  have hc := h.maximum_bound hl v ht hB hB0.le hh hy
  have hb := geometric_criterion k hl hB0.le hy ht' hε hyt hr (Nat.le_ceil _)
    (h.exact.nonnegative hl v ht) hc
  have he := h.criterion hl v k ht hr hb
  refine ⟨hr,h.converges hl v ht (by positivity) _ _,hb,he,?_⟩
  rw [repeat_length,block_length,sourceNumTerms,sourceMacroCount,Nat.add_sub_cancel]
  push_cast
  rfl

/-- The two computed maxima from (6) and the closing directions
give a sufficient integer count and a length bound with one
additive block, without a bound on ambient generator norms. -/
theorem Represents.source_segments (h : Represents hs X H γ)
    (hB : 0 < rowMax γ) (v : D) (ht : 0 ≤ t) (hl : 0 < hs.length) (k : ℕ)
    (hε : 0 < ε) (hyt : ε ≤ height H (fun s => X.act s v) t * t) :
    let y := height H (fun s => X.act s v) t
    Accounted hs X v k (rowMax γ) y t ε ∧
    sourceNumTerms (k+1) hs.length (rowMax γ) y t ε ≤
      10*eq5Bound (k+1) hs.length (rowMax γ) y t ε + sourceMacroCount hs.length (k+1) := by
  have hc (i : J) := h.continuous i v
  have hy := height_nn hc ht
  exact ⟨h.accounted (rowMax_bound γ) hB (fun _ ha => height_bound hc ha) hy ht hl k hε hyt,
    cost_rounded (by positivity) (by positivity) hB.le hy ht hε⟩

/-- At fixed nondegenerate scales the clean multiple of the
expression in (5) holds on a positive precision interval. -/
theorem Represents.small_precision (h : Represents hs X H γ)
    (hB : RowBound γ B) (hB0 : 0 < B)
    (hh : ∀ a ∈ Icc 0 t, ∀ i, ‖H i (X.act a v)‖ ≤ y) (hy : 0 < y) (ht : 0 < t)
    (hl : 0 < hs.length) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Accounted hs X v k B y t ε ∧
      sourceNumTerms (k+1) hs.length B y t ε ≤ 20 * eq5Bound (k+1) hs.length B y t ε := by
  have hl' : 0 < (hs.length:ℝ) := by positivity
  refine ⟨_,threshold_pos (k+1) hl' hB0 hy ht,?_⟩
  intro ε hε hδ
  obtain ⟨hyt,hr⟩ := threshold_regime (by positivity) hl' hB0 hy ht hε hδ
  exact ⟨h.accounted hB hB0 hh hy.le ht.le hl k hε hyt,
    cost_clean (by positivity) hl' hB0.le hy.le ht.le hε hr⟩

/-- For vanishing structure coefficients a single block is exact,
even when individual generators are unbounded on the ambient space. -/
theorem Represents.commuting (h : Represents hs X H γ) (hB : rowMax γ = 0)
    (v : D) (ht : 0 ≤ t) (hl : 0 < hs.length) (k : ℕ) :
    Simulates hs X v k 1 t 0 := by
  refine h.criterion hl v k ht (by norm_num) ?_
  have hh := h.profile hl v ht
  rw [hB] at hh
  have hy := height_nn (fun i => h.continuous i v) ht
  have hb := budget_geometric (2*hs.length*5^k) (2*(k+1)) 1 ht
    le_rfl hy hh (h.exact.nonnegative hl v ht) (by norm_num [ratio])
  simpa [ratio] using hb

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
