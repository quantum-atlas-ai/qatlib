/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Concentration at fixed offsets and the planar readout bounds

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ a δ C : ℝ} {side : Bool}

/-- A sufficiently small normalized numerator forces the uniform-state
overlap on the indicated branch to approach one. -/
theorem concentration.close (h : concentration side n d γ a C)
    (ha : 0 < a) (hc : C ≤ (n:ℝ)^d * a^2 * δ) (w : V n d) :
    ∃ i, branch side γ w i ∧ 1 - δ ≤ mass γ w i := by
  obtain ⟨i,hi,_,hm⟩ := h w
  have he := le_of_mul_le_mul_left (hm.trans hc) (mul_pos (volume_pos n d) (sq_pos_of_pos ha))
  exact ⟨i,hi,by linarith⟩

/-- A common linear numerator bound across dimensions three and above. -/
theorem rate_linear (n d : ℕ) [NeZero n] :
    transitionRate n d ≤ (3 + (4*3^d+1)/256) * n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have he : 0 < (4*(3:ℝ)^d + 1)/256 := by positivity
  have hi := mul_le_mul_of_nonneg_left hn he.le
  unfold transitionRate
  split
  · linarith
  split
  · linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn)]
  · linarith

/-- At any fixed offset from the center, the claimed overlap tends to
one uniformly in mark and coupling on the indicated side. -/
theorem transition_limit (d : ℕ) (hd : 3 ≤ d) (ha : 0 < a) (he : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ, 0 < γ → ∀ w : V n d,
      (continuum d + a ≤ γ → ∃ i, branch true γ w i ∧ 1 - δ ≤ mass γ w i) ∧
      (γ + a ≤ continuum d → ∃ i, branch false γ w i ∧ 1 - δ ≤ mass γ w i) := by
  let K := 3 + (4*(3:ℝ)^d+1)/256
  have hk : 0 < K := by unfold K;positivity
  obtain ⟨m,hm⟩ := continuum_transition d hd ha
  obtain ⟨s,hs⟩ := exists_nat_gt (4*K/((a/2)^2*δ))
  refine ⟨max m s,?_⟩
  intro n hn inst γ hg w
  have hl : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hx := (div_le_iff₀ (by positivity : 0 < (a/2)^2*δ)).mp (hs.le.trans
    (Nat.cast_le.mpr (show s ≤ n by omega)))
  have h1 : transitionRate n d ≤ K*n := rate_linear n d
  have h2 := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega : 2 ≤ d))
    (by positivity : 0 ≤ (a/2)^2 * δ)
  obtain ⟨hu,hv⟩ := hm n (by omega) γ hg
  constructor
  · intro hh
    exact (hu hh).close (by positivity)
      (by linarith [mul_pos hk (zero_lt_one.trans_le hl)]) w
  · intro hh
    exact (hv hh).close (by positivity) (by linarith) w

/-- For bounded positive planar couplings, the all-time success
probability differs from its initial value by at most a fixed factor. -/
theorem planar_bounded (hg : 0 < γ) (hu : γ ≤ C) (w : V n 2) (t : ℝ) :
    (n:ℝ)^2 * success γ w t ≤ (2 * max C 1 * boxFactor 2 ^ 2)^2 := by
  obtain ⟨x,hx,hf⟩ := ground_exists γ n 2 hg
  have he := depth_mass γ w hg (hu.trans (le_max_left C 1)) (le_max_right _ _) le_rfl hx hf
  have h : ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^2) ≤ 2 * max C 1 * boxFactor 2 ^ 2 :=
    (scaled_bound γ w hg hx hf t).trans (by linarith)
  have ht := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm] at ht
  exact ht

/-- Above the planar critical rate by a fixed fraction of log N, even
the explicit unit coefficient in the text after (53) eventually suffices. -/
theorem planar_ground_loss (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ, (planarRate+a)*planarLog n ≤ γ →
      ∀ w : V n 2, ∃ i, branch true γ w i ∧
      1 - mass γ w i ≤ 1 / (a*planarLog n)^2 := by
  obtain ⟨m,hm⟩ := planar_transition ha
  obtain ⟨k,hk⟩ := planar_center ha
  refine ⟨max m k,?_⟩
  intro n hn inst γ hg w
  have hl := (hk n (by omega)).1
  have hq : 0 < planarRate := by unfold planarRate;positivity
  have hp : 0 < γ := lt_of_lt_of_le (by positivity) hg
  obtain ⟨i,hi,_,hu⟩ := (hm n (by omega) γ hp).1 hg w
  refine ⟨i,hi,?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (volume_pos n 2)
  linarith [sq_nonneg (n:ℝ)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
