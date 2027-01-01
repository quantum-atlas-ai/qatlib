/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The charged ceiling at the full closing-family height
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {γ : J → J → J → ℝ} {gs : List (Flow D)}


open UniformSpace (Completion)
open SourceTermCount

/-- The maximum over the entire closing family along the
trajectory constructed from the active summands. -/
def Presentation.fullHeight (h : Presentation gs H γ) (v : D) (t : ℝ) :=
  height H (fun s => h.flow.act s v) t

/-- The active-only maximum, corresponding to the default
index range stated immediately after (3). -/
def Presentation.activeHeight (h : Presentation gs H γ) (v : D) (t : ℝ) :=
  maximum gs h.flow v t 0

/-- The active maximum never exceeds the full one. -/
theorem Presentation.height_le (h : Presentation gs H γ) (hl : 0 < gs.length)
    (v : D) {t : ℝ} (ht : 0 ≤ t) : h.activeHeight v t ≤ h.fullHeight v t := by
  have : Nonempty J := h.nonempty hl
  simpa only [pow_zero,one_mul] using! h.invariant.represents.profile hl v ht 0

/-- Equation (14) for a supplied, possibly nonminimal height
and row bound. A single physical word works on the norm closure
of the full height class, with one explicit block of overhead. -/
theorem Presentation.uniform (h : Presentation gs H γ) (hl : 0 < gs.length)
    {B y t ε : ℝ} (hB : RowBound γ B) (hB₀ : 0 < B) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (he : 0 < ε) (hr : ε ≤ y*t) (k : ℕ) :
    let r := sourceSegments (k+1) gs.length B y t ε
    let w := execution gs k r t
    0 < r ∧ w.length = r*(2*gs.length*5^k) ∧
    (w.length:ℝ) = sourceNumTerms (k+1) gs.length B y t ε ∧
    (w.length:ℝ) ≤ 10*eq5Bound (k+1) gs.length B y t ε + sourceMacroCount gs.length (k+1) ∧
    ∀ z ∈ closure (inputs H h.flow t y), Approximates gs z t ε w := by
  have : Nonempty J := h.nonempty hl
  let r := sourceSegments (k+1) gs.length B y t ε
  have hw : ((execution gs k r t).length:ℝ) = sourceNumTerms (k+1) gs.length B y t ε := by
    rw [execution_length,sourceNumTerms,sourceMacroCount,Nat.add_sub_cancel]
    push_cast
    rfl
  refine ⟨segments_pos _ (by exact_mod_cast hl) hB₀ hy ht he hr,execution_length _ _ _ _,hw,
    hw.trans_le (cost_rounded (by positivity) (by positivity) hB₀.le hy ht he),fun z hz =>
    ⟨h.unique,permitted _ _ _ _,fun U hu => ?_⟩⟩
  rw [← h.total] at hu
  exact h.invariant.uniform hu hB hB₀ hy ht hl k he hr z hz

/-- The actual (6) and the full-family height give (5) and
(14) on the same recursive pulse list. Its exact-orbit series
is convergent and meets the original budget in (4). -/
theorem Presentation.ceiling (h : Presentation gs H γ) (hl : 0 < gs.length)
    (v : D) {t ε : ℝ} (hB : 0 < rowMax γ) (ht : 0 ≤ t)
    (he : 0 < ε) (hr : ε ≤ h.fullHeight v t * t) (k : ℕ) :
    let B := rowMax γ
    let y := h.fullHeight v t
    let r := sourceSegments (k+1) gs.length B y t ε
    let w := execution gs k r t
    Accounted gs h.flow v k B y t ε ∧
    w.length = r*(2*gs.length*5^k) ∧
    (w.length:ℝ) ≤ 10*eq5Bound (k+1) gs.length B y t ε + sourceMacroCount gs.length (k+1) ∧
    Approximates gs (v : Completion D) t ε w := by
  have : Nonempty J := h.nonempty hl
  have hy := height_nn (fun i => h.invariant.total.continuous i v) ht
  obtain ⟨ha,_⟩ := h.invariant.source_segments hB v ht hl k he hr
  obtain ⟨_,hw,_,hc,hp⟩ := h.uniform hl (rowMax_bound γ) hB hy ht he hr k
  exact ⟨ha,hw,hc,hp _ (subset_closure ⟨v,rfl,
    fun _ hs => height_bound (fun i => h.invariant.total.continuous i v) hs⟩)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
