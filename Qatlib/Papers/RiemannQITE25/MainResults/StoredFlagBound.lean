/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.TreePrefix
public import Qatlib.Papers.RiemannQITE25.MainResults.JointErasure
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A cost obstruction allowing joint erasure of all stored AND flags

In Section 3.1 of arXiv:2504.01065v1 assume n−2 separate binary
prefix computations and a final writer allowed to access the full
register. At the phase pulse all original control bits and all n−1
binary results are present at their own addresses, up to arbitrary
phases. After it a complete exact instrument may interact across
subtrees, employ any extra initially clean wires, and vary operations
according to earlier outcomes. The bound uses executed two-wire gates
and does not assign a price to measurement or classical control.

The result does not cover fusion across prefix joins, a different
encoding at the phase, a pre-entangled workspace, postselection or
approximate recovery. It does not require a particular compiler.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.StoredFlagBound

open FlagTree TreePrefix TreeChannel FlagAddress FlagLimit FlagLowerBound
open FlagLayers FlagObstruction JointErasure
open Qatlib.Foundations.PureStateMath

variable {W : Type} [Fintype W] [DecidableEq W] {T : FlagTree.Tree W}

/-- The final operation fills the remaining flag while retaining the
preceding results. A different scalar phase is allowed at every address. -/
def Fills (T : FlagTree.Tree W) (w : LastFlag.Writer W) : Prop :=
  ∀ A, ∃ z : ℂ, z ≠ 0 ∧ ∀ y, LastFlag.execute w y (before T A) =
    if y = stored T (address T A) then z else 0

/-- The final writer detects the all-match address in the original data. -/
theorem recognizes (hv : Valid T) {w : LastFlag.Writer W} (hf : Fills T w) :
    Recognizes (before T) (root T) (LastFlag.execute w) := by
  have hx (A) : LastFlag.execute w (stored T (address T A)) (before T A) ≠ 0 := by
    obtain ⟨z,hz,he⟩ := hf A
    simpa only [he, ite_true] using hz
  refine ⟨fun A => ⟨_,hx A⟩,?_,⟨_,hx Finset.univ,?_⟩⟩
  · intro A y hy hit
    obtain ⟨z,_,he⟩ := hf A
    have h : y = stored T (address T A) := by
      by_contra hn
      rw [he,ite_eq_right hn] at hy
      contradiction
    rw [h,root_match hv] at hit
    have h' := of_decide_eq_true hit
    exact Finset.map_injective (index T) (h'.trans (all_indices T).symm)
  · rw [root_match hv]
    exact decide_eq_true (all_indices T)

/-- Even with full physical access for the last writer, a binary prefix
of independent detections pays at least three interactions per join. -/
theorem forward (hv : Valid T) {parts : List (List Layer)}
    (hn : parts.length + 2 = (leaves T).card)
    (hp : ∀ a ∈ parts, Detects (slices (compute a)))
    {w : LastFlag.Writer W} (hw : LastFlag.allowed w) (hf : Fills T w) :
    3 * ((leaves T).card - 1) ≤ ForwardCost.total parts w :=
  ForwardCost.forward hn hp (labels hv) (fun _ => by simp [before]) w hw (recognizes hv hf)

variable {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
variable {d : Address T → ℂ} {r : ℝ} {H : J → History W}

/-- Actual recovery probabilities give a deficit of at least half a
gate in the measured count of pp. 5–6. No term from footnote 3 is
assumed in deriving this inequality. -/
theorem reported_gap (hv : Valid T) {parts : List (List Layer)}
    (hn : parts.length + 2 = (leaves T).card)
    (hp : ∀ a ∈ parts, Detects (slices (compute a)))
    {w : LastFlag.Writer W} (hw : LastFlag.allowed w) (hf : Fills T w)
    (ht : Complete T (branch ∘ H)) (hc : Correct T d (branch ∘ H) r)
    (hd : ∀ x, ‖d x‖ = 1) {ψ : QState (Address T × R)} (hψ : Normalized ψ) :
    (GateCount.dbqiteEntanglingCount (leaves T).card true : ℝ) + 1/2 ≤
      (ForwardCost.total parts w : ℝ) + expense T d r H ψ := by
  have h₀ : 2 ≤ (leaves T).card := by omega
  have h₁ : (↑(3 * ((leaves T).card - 1) : ℕ) : ℝ) ≤ ForwardCost.total parts w :=
    Nat.cast_le.mpr (forward hv hn hp hw hf)
  have h₂ := JointErasure.lower hv ht hc hd hψ
  rw [Nat.cast_mul,Nat.cast_sub (by omega)] at h₁
  rw [GateCount.dbqite_entangling_count_midCircuit _ h₀]
  norm_num at h₁ ⊢
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.StoredFlagBound
