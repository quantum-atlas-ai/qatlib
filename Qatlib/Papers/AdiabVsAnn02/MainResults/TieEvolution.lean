/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The complete sequence of uniform-site transitions

A backward induction transports estimates for arbitrary bounded
payoffs. At the next earlier time the test already includes the
true dynamics of the suffix. The cost of comparison accumulates
once for each proposed transition.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

variable {n t : ℕ} {f : Bits n → ℝ}

/-- Expectation after the first t prescribed baths, from the uniform
initial string. The actual cost and uniform-site rule are used. -/
def actual (n t : ℕ) (f : Bits n → ℝ) :=
  avg (fair n) ((schedule n t).foldr (uniformStep (cost n)) f)

/-- Product equilibrium of the comparison process. -/
def reference (n : ℕ) (b : Bath) (f : Bits n → ℝ) :=
  avg (ones (fun _ => target b.rate)) f

private theorem actual_next (n t : ℕ) (f : Bits n → ℝ) :
    actual n (t+1) f = actual n t (uniformStep (cost n) (bath n (t+1)) f) := by
  simp only [actual,schedule_next,List.foldr_append,List.foldr_cons,List.foldr_nil]

private theorem estimate (hn : 4 ≤ n) (ht : t ≤ n^5) (hf : Payoff f) (a d c : ℝ)
    (hd : 0 ≤ d)
    (h : ∀ p : Fin n → ℝ, Balanced (bath n t).rate p →
      |avg (ones p) f-c| ≤ a+d*error (bath n t).rate p) :
    |actual n t f-c| ≤ a+d*budget n t+t*(255/256:ℝ)^n := by
  have hp : 0 < n := by omega
  induction t generalizing f a d with
  | zero =>
    have h₀ : Balanced (bath n 0).rate (fair n) := by
      rw [initial hp]
      intro i
      exact ⟨le_rfl,le_rfl⟩
    have he : ones (fair n) = fair n := by funext i; norm_num [ones,fair]
    have hu := h _ h₀
    have hw : error (bath n 0).rate (fair n) = 0 := by
      rw [initial hp]
      norm_num [error,fair,target]
    have hb : budget n 0 = 0 := by
      unfold budget
      rw [Nat.cast_zero,zero_div,min_eq_left (by positivity)]
    rw [he,hw,mul_zero,add_zero] at hu
    simpa [actual,schedule,hb] using hu
  | succ t ih =>
    let b := bath n (t+1)
    let u := factor n b.rate
    have hu : 0 ≤ u := (factor_bounds hp b).1
    have hc : b.rate ≤ (bath n t).rate := by
      unfold b
      rw [← sub_nonneg,difference hp ht]
      positivity
    have hg : Payoff (uniformStep (cost n) b f) :=
      uniform_bounded hp _ _ _ hf
    have hr (p : Fin n → ℝ) (hx : Balanced (bath n t).rate p) :
        |avg (ones p) (uniformStep (cost n) b f)-c| ≤
          ((255/256:ℝ)^n+a+d*u*(1/(n:ℝ)^4))+d*u*error (bath n t).rate p := by
      apply (transfer hn hf hx hc a d c h).trans
      have hm := mul_le_mul_of_nonneg_left (motion hp ht p) (mul_nonneg hd hu)
      change d*u*error b.rate p ≤ _ at hm
      change (255/256:ℝ)^n + a + d*(u*error b.rate p) ≤ _
      linarith only [hm]
    rw [actual_next]
    apply (ih (by omega) hg _ _ (mul_nonneg hd hu) hr).trans
    have hh := mul_le_mul_of_nonneg_left (budget_next hp ht) hd
    change d*(u*(budget n t+1/(n:ℝ)^4)) ≤ _ at hh
    rw [Nat.cast_succ]
    linarith only [hh]

/-- Uniform estimate against the equilibrium of the comparison
process at the current rate. It is valid for every bounded test
at every time in the prescribed schedule. -/
theorem reference_bound (hn : 4 ≤ n) (ht : t ≤ n^5) (hf : Payoff f) :
    |actual n t f-reference n (bath n t) f| ≤ 2/(n:ℝ)+(n:ℝ)^5*(255/256:ℝ)^n := by
  apply (estimate hn ht hf 0 2 _ (by norm_num) (by
    intro p hp
    rw [zero_add]
    exact against_product hf hp)).trans
  rw [zero_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (show 2*(1/(n:ℝ)) = 2/n by ring)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
