/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Probes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Translated homogeneous moments exceed every polynomial scale
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- A positive scalar lower bound on the positive ray gives
a lower bound on the homogeneous moment of a translated packet. -/
theorem probe_lower (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {c a : ℝ} (hc : 0 < c)
    (ha : 2 ≤ a) (h : ∀ t : ℝ, 1 ≤ t → c*t^n ≤ f t) :
    (c*(∫ x, seed x)/2^n)*a^n ≤ ‖mass (times f hf (probe a))‖ := by
  have ha₀ : 0 ≤ a := by linarith
  have hs : Integrable seed volume := seed.continuous.integrable_of_hasCompactSupport seed.hasCompactSupport
  have hi : Integrable (fun x => f (x+a)*seed x) volume :=
    (show Continuous fun x => f (x+a)*seed x from
      (hf.continuous.comp (continuous_id.add continuous_const)).mul seed.continuous).integrable_of_hasCompactSupport
      seed.hasCompactSupport.mul_left
  have hh : (∫ x, c*(a/2)^n*seed x) ≤ ∫ x, f (x+a)*seed x := by
    apply integral_mono (hs.const_mul _) hi
    intro x
    change c*(a/2)^n*seed x ≤ f (x+a)*seed x
    by_cases hx : seed x = 0
    · rw [hx,mul_zero,mul_zero]
    obtain ⟨h₁,h₂⟩ := seed_location ha hx
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) hc.le).trans
        (h _ h₁)) seed.nonneg
  rw [probe_integral,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (hh.trans (le_abs_self _))
  rw [integral_const_mul,div_pow]
  exact le_of_eq (by ring)

/-- Both homogeneous moments of a positive translate dominate
every fixed polynomial order, with a common positive constant. -/
theorem simultaneous_growth (d n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 2 ≤ a →
      K*a^n ≤ ‖first d (probe a)‖ ∧ K*a^n ≤ ‖second d (probe a)‖ := by
  obtain ⟨c,hc,h⟩ := grows d n
  have hi : 0 < ∫ x, seed x := seed.integral_pos
  refine ⟨c*(∫ x, seed x)/2^n,by positivity,fun a ha => ?_⟩
  exact ⟨probe_lower _ (primary_smooth d) hc ha (fun t ht => (h t ht).1),
    probe_lower _ (secondary_smooth d) hc ha (fun t ht => (h t ht).2)⟩

/-- In particular both moments are nonzero at the fixed
positive center two. -/
theorem both_nonzero (d : ℕ) :
    first d (probe 2) ≠ 0 ∧ second d (probe 2) ≠ 0 := by
  obtain ⟨K,hK,h⟩ := simultaneous_growth d 0
  have hh := h 2 le_rfl
  rw [pow_zero,mul_one] at hh
  exact ⟨norm_pos_iff.mp (hK.trans_le hh.1),norm_pos_iff.mp (hK.trans_le hh.2)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
