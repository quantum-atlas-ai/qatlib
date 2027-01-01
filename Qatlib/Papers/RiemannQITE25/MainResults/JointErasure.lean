/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.TreeMass
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Joint erasure of the complete control tree

For the measured variant in Section 3.1 of arXiv:2504.01065v1, we
allow different two-wire interaction patterns and local operations
in each fine record. The records together must implement a complete
instrument on the physical register. The bound requires exact recovery
as a channel for just the specified phase angle, with no postselection.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.JointErasure

open Matrix FlagTree WireSeparation TreeCapacity RecordPartition TreeChannel
open Qatlib.Foundations.PureStateMath

/-- The terminal local maps and the ordered list of interactions
on one fully resolved branch of the measurement and feedback. -/
structure History (W : Type) where
  /-- Final local maps include local readout of unused work bits. -/
  finish : W → Matrix Bool Bool ℂ
  /-- Each element includes one joint operation and arbitrary spectator maps. -/
  gates : List (Interaction W)

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] {T : FlagTree.Tree W}
variable {d : Address T → ℂ} {r : ℝ}

/-- The physical matrix of one record, before restricting to reset output rows. -/
def branch (h : History W) : Map W := run h.finish h.gates

/-- The complete transfer matrix of a branch, including the addressed phase. -/
def action (T : FlagTree.Tree W) (d : Address T → ℂ) (r : ℝ) (h : History W) :
    Matrix (Address T) (Address T) ℂ :=
  readout T (branch h) * (pulse T r * encode T d)

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The charge uses Born probabilities on the actual input and
counts only two-wire operations executed in that branch. -/
def expense (T : FlagTree.Tree W) (d : Address T → ℂ) (r : ℝ) (H : J → History W)
    (ψ : QState (Address T × R)) : ℝ :=
  ∑ k, (∑ y, ‖(TensorGate (action T d r (H k)) (1 : Matrix R R ℂ) *ᵥ ψ) y‖ ^ 2) *
    ((H k).gates.length : ℝ)

variable {H : J → History W}

/-- Summing expected loads across the joins gives one half per join. -/
theorem loads (hv : Valid T) (ht : Complete T (branch ∘ H))
    (hc : Correct T d (branch ∘ H) r) (hd : ∀ x, ‖d x‖ = 1)
    (p : J → W → W)
    (hs : ∀ k S, Respects (p k) S → Separate S (branch (H k))) :
    ((joins T).length : ℝ) / 2 ≤ ∑ k, ‖scalar T d (branch (H k))‖ ^ 2 *
      (((joins T).map (load (p k))).sum : ℝ) := by
  have h (L : List (Fork W)) (hL : ∀ j ∈ L, j ∈ joins T) :
      (L.length : ℝ) / 2 ≤ ∑ k, ‖scalar T d (branch (H k))‖ ^ 2 *
        ((L.map (load (p k))).sum : ℝ) := by
    induction L with
    | nil => simp
    | cons j js ih =>
      have h₁ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      have h₂ := TreeMass.expected hv (hL j (by simp)) ht hc hd p hs
      simp only [Function.comp_apply] at h₂
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,
        mul_add,Finset.sum_add_distrib]
      linarith
  exact h _ fun _ h => h

/-- Any collective erasure of a fully stored binary tree costs at least
(n−1)/2 interactions in expectation, on every normalized input and
even with an arbitrary finite reference entangled with the data. -/
theorem lower (hv : Valid T) (ht : Complete T (branch ∘ H))
    (hc : Correct T d (branch ∘ H) r) (hd : ∀ x, ‖d x‖ = 1)
    {ψ : QState (Address T × R)} (hψ : Normalized ψ) :
    ((leaves T).card - 1 : ℝ) / 2 ≤ expense T d r H ψ := by
  choose p hp hs using fun k => partition (H k).finish (H k).gates
  have h₀ : ((leaves T).card : ℝ) - 1 = (joins T).length := by
    rw [← count hv,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  rw [h₀]
  refine le_trans (loads hv ht hc hd p hs) ?_
  apply Finset.sum_le_sum
  intro k _
  unfold action
  rw [show branch (H k) = (branch ∘ H) k from rfl, TreeMass.born hv hc k hψ]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (TreeCapacity.total hv (hp k))) (sq_nonneg _)

end Qatlib.Papers.RiemannQITE25.MainResults.JointErasure
