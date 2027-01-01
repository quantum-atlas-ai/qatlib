/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.PlanarFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A matching planar upper time at logarithmically growing hopping

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- The square torus permits order N/ln N time if a hopping ceiling
of order ln N is allowed. The marking coefficient is fixed to one.
Every precision and speed bound is held fixed before taking n large. -/
theorem adiabatic_two {B ε σ : ℝ} (hb : 0 < B) (he : 0 < ε) (hs : 0 < σ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (T : ℝ) (γ : ℝ → ℝ), T ≤ C*((n:ℝ)^2/(1+Real.log n)) ∧
        Adiabatic n 2 B (D*(1+Real.log n)) ε σ T γ := by
  let L := 1+8/ε
  let K := planarPace L ε σ
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hk : 0 < K := (planarPace_control hl he hs).1
  refine ⟨(ε/4+K*L+3*K)*(16*Real.pi),B+L+2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,planarGain_available,planarGain_budget hl,
    ramp_speed_eventually (by decide : 0 < 2) B he hs] with n hn ha hm hr
  intro inst
  obtain ⟨hg,hg'⟩ := ha
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at hr
  obtain ⟨T,γ,ht,hA⟩ := planar_finite (L:=L) (K:=K) hn hb he hs rfl rfl hg hg' hm hr
  refine ⟨T,γ,ht.trans_eq ?_,hA.with_cap ?_⟩
  · rw [planarGain,div_div_eq_mul_div]
    ring
  · have hu := (hA.bounded 0 (Set.left_mem_Icc.mpr hA.time.le)).2
    have hx := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn.le)
    unfold planarMaximum at hu
    linarith [mul_nonneg (by positivity : 0 ≤ B+L) hx]

/-- This schedule beats every fixed positive fraction of the volume.
The explicit logarithmic ceiling distinguishes this statement from
the fixed-strength assumption in the bounded-rate lower bound. -/
theorem adiabatic_speedup_two {B ε σ : ℝ} (hb : 0 < B) (he : 0 < ε) (hs : 0 < σ) :
    ∃ D : ℝ, 0 < D ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (T : ℝ) (γ : ℝ → ℝ), T < c*(n:ℝ)^2 ∧
        Adiabatic n 2 B (D*(1+Real.log n)) ε σ T γ := by
  obtain ⟨C,D,_,hd,h⟩ := adiabatic_two hb he hs
  refine ⟨D,hd,fun c hc => ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually (eventually_gt_atTop (C/c))] with n hn hx
  intro inst
  obtain ⟨T,γ,hT,hA⟩ := hn
  refine ⟨T,γ,hT.trans_lt ?_,hA⟩
  have hu := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (NeZero.pos n))
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have hh : C < c*(1+Real.log n) := by linarith [(div_lt_iff₀ hc).mp hx]
  linarith [mul_lt_mul_of_pos_right hh (volume_pos n 2)]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
