/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Column
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-pass matrix placement for any depth

Compute each positive column once. A single weight is shared between
the entries of its column. The last pass computes the center row
and uses conjugation to read out the infinite-degree observable.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- The paths visited in a pass with cutoff t. -/
def histories (p t : ℕ) := Finset.univ.filter (fun a : Bits p => T a ≤ t)

variable (β γ : Fin p → ℝ)

/-- One complex weight for each visited path, using only earlier columns. -/
def placedWeight (M : Fin p → Fin p → ℂ) (a : Bits p) :=
  f β a * Complex.exp (exponent γ a M)

/-- Compute all row updates of this column in the same sum. -/
def updates (M : Fin p → Fin p → ℂ) (s : Fin p) : Fin p → ℂ :=
  ∑ a ∈ histories p s.val, fun r => placedWeight β γ M a * rowFactor r s a

/-- The table after all column indices below t have been processed.
The zero-based column 0 contains no entry. -/
def place : ℕ → Fin p → Fin p → ℂ
  | 0 => fun _ _ => 0
  | t+1 =>
    let M := place t
    fun r s => if s.val = t ∧ r < s then updates β γ M s r else M r s

variable {t : ℕ} {M : Fin p → Fin p → ℂ}

theorem placedWeight_eq (h : agrees t M (upper (G β γ p))) {a : Bits p} (ha : T a ≤ t) :
    placedWeight β γ M a = weight β γ p a := by
  rw [placedWeight,exponent_agree γ h ha,← triangular_message,weight,
    H_stable β γ ((depth_bound a).trans (Nat.le_succ p)) (depth_bound a)]

theorem updates_eq {r s : Fin p} (hrs : r < s)
    (h : agrees s.val M (upper (G β γ p))) :
    updates β γ M s r = G β γ p (left r) (left s) := by
  rw [G_column β γ p r s hrs,updates,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [placedWeight_eq β γ h (Finset.mem_filter.mp ha).2]

/-- The computed prefix agrees with the depth-p matrix on all the
entries it should already have filled. -/
theorem placed (t : ℕ) : agrees t (place β γ t) (upper (G β γ p)) := by
  induction t with
  | zero => exact fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ t ih =>
    intro r s hrs hs
    rw [place]
    by_cases ht : s.val = t
    · simp only [ht,hrs,and_self,ite_true]
      exact updates_eq β γ hrs (ht.symm ▸ ih)
    · simp only [ht,false_and,ite_false]
      exact ih r s hrs (by omega)

/-- The final pass on all paths. -/
def center : Fin p → ℂ :=
  ∑ a ∈ histories p p, fun r =>
    placedWeight β γ (place β γ p) a * zz (a (middle p)) (a (left r))

theorem center_eq (r : Fin p) : center β γ r = G β γ p (middle p) (left r) := by
  have hs : histories p p = Finset.univ := by
    ext a
    simp [histories,depth_bound a]
  rw [center,hs,Finset.sum_apply,G_moment,moment]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [placedWeight_eq β γ (placed β γ p) (depth_bound a)]

/-- Line 16 of the algorithm on page 36. -/
def readColumn (x : Fin p → ℂ) :=
  (Complex.I / 2) * ∑ r, (γ r : ℂ) * (x r ^ 2 - star (x r) ^ 2)

/-- No recursive evaluation of past matrices is needed at readout. -/
theorem placement_value : readColumn γ (center β γ) = nuPInf β γ := by
  unfold readColumn nuPInf
  change _ = (Complex.I / 2) * ∑ j : Pos p, (Gamma γ j : ℂ) * G β γ p (middle p) j ^ 2
  rw [sum_sites,center_angle,Complex.ofReal_zero,zero_mul,zero_add]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(angles γ r).1,(angles γ r).2,Complex.ofReal_neg,center_eq,
    G_center β γ p r,star_star]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
