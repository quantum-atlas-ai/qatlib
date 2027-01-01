/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Ceiling
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Heights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero structure norm, rounding and initial-state bounds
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

/-- With zero structure norm one actual block is exact on every
input. This treats the degenerate case where the bare expression
for the number of segments would round to zero. -/
theorem Presentation.commuting (h : Presentation gs H γ) (hl : 0 < gs.length)
    (hB : rowMax γ = 0) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    let w := execution gs k 1 t
    w.length = 2*gs.length*5^k ∧ ∀ z : Completion D, Approximates gs z t 0 w := by
  have : Nonempty J := h.nonempty hl
  refine ⟨by rw [execution_length,one_mul],fun z =>
    ⟨h.unique,permitted _ _ _ _,fun U hu => ?_⟩⟩
  rw [← h.total] at hu
  rw [h.invariant.exact_block hu hB ht hl k,sub_self,norm_zero]

/-- At fixed positive time and nondegenerate scales, all
sufficiently small positive precisions admit the actual rounded
word within a constant multiple of (5), with no additive term. -/
theorem Presentation.asymptotic (h : Presentation gs H γ) (hl : 0 < gs.length)
    (v : D) (k : ℕ) {t : ℝ} (ht : 0 < t) (hB : 0 < rowMax γ)
    (hy : 0 < h.fullHeight v t) :
    let B := rowMax γ
    let y := h.fullHeight v t
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      let r := sourceSegments (k+1) gs.length B y t ε
      let w := execution gs k r t
      0 < r ∧ (w.length:ℝ) ≤ 20*eq5Bound (k+1) gs.length B y t ε ∧
      Approximates gs (v : Completion D) t ε w := by
  have hL : 0 < (gs.length:ℝ) := by positivity
  refine ⟨_,threshold_pos (k+1) hL hB hy ht,fun ε he hd => ?_⟩
  obtain ⟨hr,hc⟩ := threshold_regime (Nat.succ_pos k) hL hB hy ht he hd
  obtain ⟨hp,_,hw,_,ha⟩ := h.uniform hl (rowMax_bound γ) hB hy.le ht.le he hr k
  exact ⟨hp,hw.trans_le (cost_clean (Nat.succ_pos k) hL hB.le hy.le ht.le he hc),
    ha _ (subset_closure ⟨v,rfl,fun _ hs =>
      height_bound (fun i => h.invariant.total.continuous i v) hs⟩)⟩

/-- A sufficient full-family height bound using only the
initial state, the row estimate, the active count and time. -/
theorem Presentation.initial (h : Presentation gs H γ) (hl : 0 < gs.length)
    (v : D) {t B y : ℝ} (ht : 0 ≤ t) (hb : RowBound γ B) (hB : 0 ≤ B)
    (hy : 0 ≤ y) (hv : ∀ i, ‖H i v‖ ≤ y) :
    h.fullHeight v t ≤ y * Real.exp (gs.length*B*t) := by
  have : Nonempty J := h.nonempty hl
  obtain ⟨i,s,hs,he⟩ := height_attained (fun i => h.invariant.total.continuous i v) ht
  have hu := graph_growth h.invariant.total (by positivity) hy
    (total_row h.invariant hb) v hv hs.1 i
  refine he.symm.trans_le (hu.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))) hy

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
