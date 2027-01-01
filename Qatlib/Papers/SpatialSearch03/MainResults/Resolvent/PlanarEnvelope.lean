/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Absorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-coupling growth control of the marked signal in dimension two

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]


variable {γ t : ℝ} {r : ℕ} {w : V n 2}

/-- At large coupling, the growth rate of the signal over intermediate times
costs an inverse power of the coupling. -/
theorem planar_fast_rate (hg : 1024 ≤ γ) (ht : 0 ≤ t) (w : V n 2) :
    ‖signal γ w t‖ * n ≤ 2 + 6 * (t/γ) := by
  obtain ⟨s,hs,hl,hu⟩ := planar_radius n hg
  have hp : 0 < γ := by linarith
  have hx := signal_fourier γ w t
  rw [Real.sqrt_sq (Nat.cast_nonneg _),← add_sum_erase _ _ (mem_univ 0),
    ← sum_filter_add_sum_filter_not _ (fun m => maxNorm n m ≤ s)] at hx
  have he : (∑ m ∈ core n 2 s, coeff γ w t m) ≤ 3 * (t/γ) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
    exact core_amplitude hp ht w hl
  have hf := outer_amplitude hs hg hu w t
  change ‖signal γ w t‖ * n ≤ coeff γ w t 0 +
    ((∑ m ∈ core n 2 s, coeff γ w t m) + ∑ m ∈ outside n s, coeff γ w t m) at hx
  linarith [coeff_le_one γ w t 0]

def planarConstant := 2048 * boxFactor 2 ^ 2

theorem planarConstant_ge : 8 ≤ planarConstant := by
  unfold planarConstant
  linarith [one_le_pow₀ (boxFactor_ge 2) (n := 2)]

theorem planar_envelope (hg : 0 < γ) (ht : 0 ≤ t) (w : V n 2) :
    ‖signal γ w t‖ * n ≤ planarConstant * Real.sqrt (1+t) := by
  have hs : 1 ≤ Real.sqrt (1+t) := Real.le_sqrt_of_sq_le (by linarith)
  have hr := Real.sq_sqrt (show 0 ≤ 1+t by positivity)
  rcases le_or_gt γ (1024 * Real.sqrt (1+t)) with h|h
  · obtain ⟨u,hu,hf⟩ := ground_exists γ n 2 hg
    have hh := depth_mass γ w hg h (by linarith) le_rfl hu hf
    have he := scaled_bound γ w hg hu hf t
    rw [Real.sqrt_sq (Nat.cast_nonneg _)] at he
    unfold planarConstant
    linarith
  have h1 : 1024 ≤ γ := by linarith
  have h2 : t / γ ≤ Real.sqrt (1+t) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg (1+t))]
  refine (planar_fast_rate h1 ht w).trans ?_
  linarith [mul_le_mul_of_nonneg_right planarConstant_ge (Real.sqrt_nonneg (1+t))]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
