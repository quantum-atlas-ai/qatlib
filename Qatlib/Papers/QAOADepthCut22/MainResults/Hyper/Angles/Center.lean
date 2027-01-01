/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Trace

@[expose] public section

/-!
# Independence of the interaction from the final mixer

The phase at the middle bit is zero. Only off-center entries feed the
next matrix. Each iteration therefore admits a single incoming message
for the entire family of terminal mixer angles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Real

namespace Terminal

variable {p : ℕ} (k : ℕ)

private theorem same (γ : Fin p → ℝ) (A B : Pos p → Pos p → ℂ)
    (h : ∀ j l, j ≠ middle p → l ≠ middle p → A j l = B j l)
    (a b : Bits p) (hab : ∀ j, j ≠ middle p → a j = b j) :
    Hyper.exponent k γ A a = Hyper.exponent k γ B b := by
  unfold Hyper.exponent
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hj : j = middle p
  · simp [hj,center_angle]
  by_cases hl : l = middle p
  · simp [hl,center_angle]
  rw [h _ _ hj hl,hab j hj,hab l hl]

variable (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ)

/-- All final mixer choices have the same incoming message, independent
of the measured spin. -/
theorem incoming (m : ℕ) :
    ∃ h : Bits (p+1) → ℂ, Ignores h ∧ ∀ θ : ℝ,
      correlation k (append β θ) γ m = Hyper.moment (append β θ) h := by
  induction m with
  | zero => exact ⟨fun _ => 1,fun _ _ => rfl,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨h,hh,he⟩ := ih
    let A := Hyper.moment (append β 0) h
    refine ⟨fun a => Complex.exp (Hyper.exponent k γ A a),?_,?_⟩
    · intro a z
      exact congrArg Complex.exp
        (same k γ A A (fun _ _ _ _ => rfl) (assign a z) a (fun _ hi => off a z hi))
    · intro θ
      rw [correlation,he]
      refine congrArg (Hyper.moment (append β θ)) (funext fun a => congrArg Complex.exp ?_)
      exact same k γ _ _ (fun _ _ hj hl => independent β θ h hh hj hl) a a (fun _ _ => rfl)

/-- For every arity and depth, the off-center columns of the measured
row can be reconstructed from the two terminal angles 0 and π/4. -/
theorem center (m : ℕ) (θ : ℝ) {j : Pos (p+1)} (hj : j ≠ middle (p+1)) :
    correlation k (append β θ) γ m (middle (p+1)) j =
      (Real.cos (2*θ) : ℂ) * correlation k (append β 0) γ m (middle (p+1)) j +
      (Real.sin (2*θ) : ℂ) * correlation k (append β (π/4)) γ m (middle (p+1)) j := by
  obtain ⟨h,hh,he⟩ := incoming k β γ m
  rw [he,he,he]
  exact measured β θ h hh hj

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
