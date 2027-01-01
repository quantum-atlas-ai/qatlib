/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TrialRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of the ordinary terms on each edge of the test vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- Root-excited mass assigned to one adjacent pair. -/
def localMass (y : ℕ → ℝ) (j : ℕ) := ((j:ℝ)+1)*((y j)^2+(y (j+1))^2)

/-- The local mass is nonnegative. -/
theorem localMass_nonneg (y : ℕ → ℝ) (j : ℕ) : 0 ≤ localMass y j := by
  unfold localMass
  positivity

namespace Frame
variable (F : Frame d s)

private theorem fall_trial (hn : 0 < n) (j : ℕ) :
    F.fall n F.trialX (F.trialY n) j =
      F.δ*(level (n-j)-level n)*F.trialY n j +
      F.α*level (j+1)*F.trialY n (j+1) := by
  unfold fall
  rw [F.trial_rec,← F.ratio]
  linarith only [congrArg (F.δ * ·) (F.trial_root hn j)]

private theorem rise_trial (hn : 0 < n) (j : ℕ) :
    F.rise n F.trialX (F.trialY n) (j+1) =
      F.ε*F.β*level (j+1)*F.trialY n j +
      1*(level (n-j)-level n)*F.trialY n (j+1) := by
  unfold rise
  rw [Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel]
  have h := F.trial_root hn (j+1)
  rw [Nat.add_sub_cancel] at h
  linarith only [h]

private theorem two_terms (hd : 1 < d) {a b p q : ℝ} (y : ℕ → ℝ)
    (ha : a^2 ≤ budget d^3) (hb : b^2 ≤ budget d^3)
    (hp : p^2 ≤ (j:ℝ)+1) (hq : q^2 ≤ (j:ℝ)+1) :
    (a*p*y j+b*q*y (j+1))^2 ≤ 2*budget d^3*localMass y j := by
  have h₀ := budget_pos hd
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul ha hp (sq_nonneg _) (by positivity)) (sq_nonneg (y j))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul hb hq (sq_nonneg _) (by positivity)) (sq_nonneg (y (j+1)))
  unfold localMass
  linarith only [h₁,h₂,sq_nonneg (a*p*y j-b*q*y (j+1))]

private theorem powers (hd : 1 < d) :
    1 ≤ budget d^3 ∧ budget d ≤ budget d^3 ∧ budget d^2 ≤ budget d^3 := by
  have h : 1 ≤ budget d := by linarith only [budget_base hd]
  have h₁ : budget d ≤ budget d^2 := by nlinarith only [h]
  have h₂ : budget d^2 ≤ budget d^3 := by
    simpa only [pow_succ] using le_mul_of_one_le_right (sq_nonneg (budget d)) h
  exact ⟨h.trans (h₁.trans h₂),h₁.trans h₂,h₂⟩

/-- All downward test amplitudes are small in local excited mass. -/
theorem fall_trial_sq (hn : 0 < n) (hj : j ≤ n) :
    (F.fall n F.trialX (F.trialY n) j)^2 ≤ 2*budget d^3*localMass (F.trialY n) j := by
  obtain ⟨_,h₁,h₂⟩ := powers F.strong
  have ha := pow_le_pow_left₀ (abs_nonneg _) F.α_upper 2
  rw [sq_abs] at ha
  have hd : F.δ^2 ≤ budget d := F.δ_upper.trans
    (mul_le_of_le_one_right (budget_pos F.strong).le (by linarith only [F.time.1]))
  rw [F.fall_trial hn]
  refine two_terms F.strong _ (hd.trans h₁) (ha.trans h₂) ?_ ?_
  · linarith only [level_loss hj]
  · rw [level_sq,Nat.cast_add,Nat.cast_one]

/-- Upward estimate also at the additional endpoint j=n. -/
theorem rise_trial_sq (hn : 0 < n) (hj : j ≤ n) :
    (F.rise n F.trialX (F.trialY n) (j+1))^2 ≤
      2*budget d^3*localMass (F.trialY n) j := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) F.β_upper 2
  rw [sq_abs] at hb
  have h₁ : (F.ε*F.β)^2 ≤ budget d^3 := by
    rw [mul_pow,pow_succ (budget d),mul_comm (budget d^2)]
    exact mul_le_mul F.ε_upper hb (sq_nonneg _) (budget_pos F.strong).le
  rw [F.rise_trial hn]
  refine two_terms F.strong _ h₁ ?_ ?_ ?_
  · rw [one_pow]
    exact (powers F.strong).1
  · rw [level_sq,Nat.cast_add,Nat.cast_one]
  · linarith only [level_loss hj]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
