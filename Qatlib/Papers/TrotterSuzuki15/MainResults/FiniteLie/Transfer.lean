/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The precise factor for the fixed recursive word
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


open SourceTermCount
open UniformSpace (Completion)

/-- Replacing the active height by the full height costs
exactly the given positive power of their ratio. -/
theorem change_height (p : ℕ) (L B t ε : ℝ) {y Y : ℝ}
    (hy : 0 < y) (hY : 0 ≤ Y) :
    eq5Bound p L B Y t ε =
      (Y/y)^(1/(2*(p:ℝ))) * eq5Bound p L B y t ε := by
  let a := 1/(2*(p:ℝ))
  have he : (Y/y)^a * y^a = Y^a := by
    rw [Real.div_rpow hY hy.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne']
  conv_lhs =>
    unfold eq5Bound
    rw [← he]
  unfold eq5Bound
  unfold a
  ring

/-- At fixed presentation, input, time and order the original
recursive word satisfies an active-height estimate for small
positive precisions with an explicit instance-dependent factor.
The segment count must still use the full height. -/
theorem Presentation.fixed_recursive (h : Presentation gs H γ)
    (hl : 0 < gs.length) (v : D) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (hb : 0 < rowMax γ) (hy : 0 < h.activeHeight v t) :
    let B := rowMax γ
    let y := h.activeHeight v t
    let Y := h.fullHeight v t
    let C := 20*(Y/y)^(1/(2*((k+1:ℕ):ℝ)))
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      let r := sourceSegments (k+1) gs.length B Y t ε
      let w := execution gs k r t
      0 < r ∧ (w.length:ℝ) ≤ C*eq5Bound (k+1) gs.length B y t ε ∧
      Approximates gs (v : Completion D) t ε w := by
  have hY := hy.trans_le (h.height_le hl v ht.le)
  obtain ⟨δ,hδ,hp⟩ := h.asymptotic hl v k ht hb hY
  refine ⟨δ,hδ,fun ε he hε => ?_⟩
  obtain ⟨hr,hw,ha⟩ := hp ε he hε
  rw [change_height _ _ _ _ _ hy hY.le,← mul_assoc] at hw
  exact ⟨hr,hw,ha⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
