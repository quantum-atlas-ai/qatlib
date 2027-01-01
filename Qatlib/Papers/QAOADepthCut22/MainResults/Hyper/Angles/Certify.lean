/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Form
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Certifying the optimum on a real terminal-mixer line

The test can be decided entirely by integer arithmetic on a verified
transcript. Strict inequalities ensure neither rounded endpoint is
silently identified with the optimizer.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Ternary

namespace Terminal

/-- Positive sign, certified by a strict separation from zero. -/
def Above (x : Ball) := x.n + x.r < x.p

instance (x : Ball) : Decidable (Above x) := by unfold Above;infer_instance

private theorem pos {x : Ball} {a : ℝ} (h : x.Holds a) (hp : Above x) : 0 < a := by
  have hh : (x.n:ℝ) + x.r < x.p := by unfold Above at hp;exact_mod_cast hp
  rw [Ball.Holds,Ball.center,abs_le] at h
  apply lt_of_mul_lt_mul_left _ Ball.unit_real_pos.le
  rw [mul_zero]
  linarith only [hh,h.2]

/-- Three sign checks suffice to bound the maximum on the entire line. -/
def Signs (T : Table) (p l u d : ℕ) :=
  Above (-(bound T p (Ball.ratio l d))) ∧
    Above (Ball.ratio u d - start T p) ∧ Above (bound T p (Ball.ratio u d))

instance (T : Table) (p l u d : ℕ) : Decidable (Signs T p l u d) := by
  unfold Signs
  infer_instance

/-- Translate dyadic sign checks to strict bounds on the physical maximum. -/
theorem certify {T : Table} {p l u d : ℕ} {β γ : Fin (p+1) → ℝ} (h : Replayed T β γ)
    (hd : 0 < d) (hs : Signs T p l u d) :
    (l:ℝ)/d < peak (Fin.init β) γ ∧ peak (Fin.init β) γ < (u:ℝ)/d := by
  have hu := Ball.holds_ratio u d hd
  exact ⟨lower_test _ _ (neg_pos.mp (pos (h.bound_holds (Ball.holds_ratio l d hd)).neg hs.1)),
    upper_test _ _ (sub_pos.mp (pos (hu.sub h.start_holds) hs.2.1)).le
      (pos (h.bound_holds hu) hs.2.2)⟩

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
