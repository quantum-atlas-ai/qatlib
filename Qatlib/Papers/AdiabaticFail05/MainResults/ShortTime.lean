/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.ProjectorSuccess
public import Qatlib.Papers.AdiabaticFail05.MainResults.PermutationSuccess
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Short-time consequences of the two adiabatic lower bounds

In the discussions on pages 5 and 9 of [FarhiGoldstoneGutmannNagaj2008],
the relevant time scales are `E T` and `h* T`. Each can be little-o of
`√N` when the respective energy scales are bounded and the runtime is
little-o of `√N`. The first case also requires control of the number of
minimizers. All bounds below concern actual Schrödinger solutions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Filter Qatlib.Foundations.PureStateMath
open scoped Topology Asymptotics

/-- Uniformly bounded energy scales preserve the short-time hypothesis. -/
theorem short_time_scaled {E T f : ℕ → ℝ} {C : ℝ}
    (hE : ∀ᶠ n in atTop, |E n| ≤ C) (hT : T =o[atTop] f) :
    (fun n => E n * T n) =o[atTop] f := by
  apply Asymptotics.IsBigO.trans_isLittleO _ hT
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hE] with n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (by rwa [Real.norm_eq_abs]) (norm_nonneg _)

variable {N : ℕ → ℕ} {T : ℕ → ℝ}

private theorem envelope (a b : ℝ) (hN : Tendsto N atTop atTop)
    (hT : T =o[atTop] fun n => Real.sqrt (N n)) :
    Tendsto (fun n => a / (N n : ℝ) + b * (T n / Real.sqrt (N n))) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  simpa only [mul_zero, add_zero] using
    ((tendsto_const_nhds (x := a)).div_atTop hs).add (hT.tendsto_div_nhds_zero.const_mul b)

variable [∀ n, NeZero (N n)]

/-- With bounded ground-space dimension and `E T = o(√N)`, the probability
of a minimizing label tends to zero for the projector driver. -/
theorem projector_failure (hN : Tendsto N atTop atTop)
    {h : ∀ n, Fin (N n) → ℝ} {E : ℕ → ℝ}
    {ψ : ∀ n, ℝ → QState (Fin (N n))} {K : ℕ}
    (hscale : (fun n => E n * T n) =o[atTop] fun n => Real.sqrt (N n))
    (hvalid : ∀ᶠ n in atTop, 0 ≤ E n ∧ 0 ≤ T n ∧ (minima (h n)).card ≤ K ∧
      ψ n 0 = Uniform (Fin (N n)) ∧ Evolves (projectorPath (h n) (E n) (T n)) (ψ n) (T n)) :
    Tendsto (fun n => MeasureProb (ψ n (T n)) (minima (h n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (envelope K (Real.sqrt K) hN hscale) (Eventually.of_forall fun _ => measureProb_nonneg _ _) ?_
  filter_upwards [hvalid] with n hn
  obtain ⟨he, ht, hk, hinit, hψ⟩ := hn
  apply (projector_success_le he ht (minima (h n)) hψ hinit).trans
  have hb := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk : ((minima (h n)).card : ℝ) ≤ K)
    (Nat.cast_nonneg (α := ℝ) (N n))
  refine add_le_add hb ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb)
    (mul_nonneg he ht)).trans_eq ?_)
  rw [Real.sqrt_div (by positivity)]
  ring

/-- For scrambled costs and `h* T = o(√N)`, mean success over all
permutations tends to zero. Drivers, costs and schedules may vary with
the register size. -/
theorem scrambled_failure (hN : Tendsto N atTop atTop)
    {D : ∀ n, ℝ → Matrix (Fin (N n)) (Fin (N n)) ℂ} {c : ℕ → ℝ → ℝ}
    {h : ∀ n, Fin (N n) → ℝ} {v : ∀ n, QState (Fin (N n))}
    {ψ : ∀ n, Equiv.Perm (Fin (N n)) → ℝ → QState (Fin (N n))}
    (hscale : (fun n => rmsCost (h n) * T n) =o[atTop] fun n => Real.sqrt (N n))
    (hvalid : ∀ᶠ n in atTop, 0 ≤ T n ∧ h n 0 = 0 ∧ (∀ a, 0 ≤ h n a) ∧
      (∀ t ∈ Set.Ioo 0 (T n), (D n t).IsHermitian) ∧
      (∀ t ∈ Set.Ioo 0 (T n), |c n t| ≤ 1) ∧ Normalized (v n) ∧
      (∀ π, ψ n π 0 = v n) ∧
      ∀ π, Evolves (scrambledHamiltonian (D n) (c n) (h n) π) (ψ n π) (T n)) :
    Tendsto (fun n => meanSuccess (fun π => ψ n π (T n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (envelope 2 8 hN hscale) (Eventually.of_forall fun _ => ?_) ?_
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => bornProb_nonneg _ _) (by positivity)
  filter_upwards [hvalid, hN.eventually (eventually_gt_atTop 1)] with n hn hsize
  obtain ⟨ht, hzero, hp, hd, hc, hv, hinit, hψ⟩ := hn
  apply (meanSuccess_le hsize ht hzero hp hd hc hv hinit hψ).trans
  have hm : 0 ≤ 8 * rmsCost (h n) * T n :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ht
  have hle := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_self (N n:ℝ) zero_le_one)) hm
  refine (div_le_div_of_nonneg_right (add_le_add_right hle 2) (Nat.cast_nonneg (N n))).trans_eq ?_
  rw [add_div, mul_div_assoc, Real.sqrt_div_self]
  ring

/-- A vanishing mean forces the fraction of permutations attaining
any fixed positive threshold to vanish. The successful subset may be
chosen separately at every size. -/
theorem vanishing_fraction {φ : ∀ n, Equiv.Perm (Fin (N n)) → QState (Fin (N n))}
    (hmean : Tendsto (fun n => meanSuccess (φ n)) atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) (S : ∀ n, Finset (Equiv.Perm (Fin (N n))))
    (hs : ∀ᶠ n in atTop, ∀ π ∈ S n, b ≤ BornProb (φ n π) (π 0)) :
    Tendsto (fun n => ((S n).card:ℝ) / (N n).factorial) atTop (𝓝 0) := by
  have ht := hmean.div_const b
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hs] with n hn
  rw [le_div_iff₀ hb]
  have hf : 0 < ((N n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  exact meanSuccess_of_subset (φ n) hb.le (S n)
    (div_mul_cancel₀ _ hf.ne').le hn

omit [∀ n, NeZero (N n)] in
/-- A fixed experiment duration, including `π/2`, is little-o of `√N`
along every unbounded sequence tending to infinity. -/
theorem fixed_time_short (hN : Tendsto N atTop atTop) (c : ℝ) :
    (fun _ : ℕ => c) =o[atTop] fun n => Real.sqrt (N n) := by
  apply Asymptotics.isLittleO_const_left.mpr
  right
  simp only [Function.comp_def, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)

end Qatlib.Papers.AdiabaticFail05.MainResults
