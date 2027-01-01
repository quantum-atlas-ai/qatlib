/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The normalized equilibrium tail for the full spike cost

The two temperatures in Section 5 of arXiv:quant-ph/0201031v1 lie
on opposite sides of 1/log 3. The estimates include the exceptional
layer itself. At the critical value the rate equals one.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike.Equilibrium

open Finset Filter
open scoped Classical Topology

variable {x τ : ℝ}

/-- Exact fraction of equilibrium mass on the opposite side of the spike. -/
def tail (m : ℕ) (x : ℝ) :=
  (∑ w ∈ range (4*m+1), if wrong m w x then layer m w x else 0) /
    ∑ w ∈ range (4*m+1), layer m w x

private theorem positive (m : ℕ) (hx : 0 < x) :
    0 < ∑ w ∈ range (4*m+1), layer m w x := by
  refine sum_pos' (fun i _ => ?_) ⟨0,by simp,?_⟩
  · unfold layer plain
    split <;> positivity
  · unfold layer plain
    rw [Nat.choose_zero_right]
    split <;> positivity

/-- An exponential tail bound with the normalization loss counted once. -/
theorem bound (m : ℕ) (hx : 0 < x) (hu : x ≤ 1) :
    tail m x ∈ Set.Icc (0:ℝ) (2 * rate x ^ m) := by
  let W := range (4*m+1)
  let Z := ∑ w ∈ W, layer m w x
  let A := ∑ w ∈ W, if wrong m w x then layer m w x else 0
  let E := rate x ^ m * (1+x)^(4*m)
  have hz : 0 < Z := positive m hx
  have hm (w : ℕ) : 0 ≤ layer m w x := by unfold layer plain; split <;> positivity
  have ha : 0 ≤ A := sum_nonneg fun i _ => by split; exact hm i; exact le_rfl
  have he : 0 ≤ E := by unfold E rate; positivity
  have h₁ : A ≤ Z := sum_le_sum fun i _ => by split; exact le_rfl; exact hm i
  have h₂ : A ≤ E := by
    refine le_trans (sum_le_sum fun w _ => ?_) (majorant_sum m hx.le).le
    split
    · exact (layer_le ⟨hx.le,hu⟩ _ _).trans (tilt_le hx.le ‹wrong m w x›)
    · unfold majorant plain
      positivity
  have h₃ : (1+x)^(4*m) ≤ Z + E := by
    unfold Z E W
    rw [← majorant_sum m hx.le,← plain_sum,← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    by_cases h : w = m
    · have hw : wrong m w x := by
        subst w
        rcases le_total 1 (3*x) with h|h
        · exact Or.inl ⟨h,le_rfl⟩
        · exact Or.inr ⟨h,le_rfl⟩
      exact le_add_of_nonneg_of_le (hm w) (tilt_le hx.le hw)
    · rw [layer,ite_eq_right h]
      exact le_add_of_nonneg_right (by unfold majorant plain; positivity)
  change A/Z ∈ Set.Icc (0:ℝ) _
  refine ⟨div_nonneg ha hz.le,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+x)^(4*m))
  calc
    _ ≤ A/Z * (Z+E) := mul_le_mul_of_nonneg_left h₃ (div_nonneg ha hz.le)
    _ = A + A/Z * E := by rw [mul_add,div_mul_cancel₀ _ hz.ne']
    _ ≤ E + E := add_le_add h₂ (mul_le_of_le_one_left he ((div_le_one hz).mpr h₁))
    _ = _ := by unfold E; ring

/-- Strictly above the transition the opposite side includes all weights
at or below the spike. -/
theorem hot {m w : ℕ} (hτ : 0 < τ) (h : 1 / Real.log 3 < τ) :
    wrong m w (Real.exp (-(1/τ))) ↔ w ≤ m := by
  have ht := (spikeMode_gt_quarter_iff τ hτ).mpr h
  unfold spikeMode at ht
  rw [lt_div_iff₀ (by positivity)] at ht
  have he : 1 < 3 * Real.exp (-(1/τ)) := by
    rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _)]
    linarith
  simp only [wrong,he.le,not_le.mpr he,true_and,false_and,or_false]

/-- Strictly below the transition the opposite side includes all weights
at or above the spike. -/
theorem cool {m w : ℕ} (hτ : 0 < τ) (h : τ < 1 / Real.log 3) :
    wrong m w (Real.exp (-(1/τ))) ↔ m ≤ w := by
  have ht := (spikeMode_lt_quarter_iff τ hτ).mpr h
  unfold spikeMode at ht
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 1 + Real.exp (1/τ))] at ht
  have he : 3 * Real.exp (-(1/τ)) < 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    linarith
  simp only [wrong,he.le,not_le.mpr he,true_and,false_and,false_or]

/-- The full opposite-side tail probability tends to zero at every
fixed positive temperature other than the critical temperature. -/
theorem concentration (hτ : 0 < τ) (h : τ ≠ 1 / Real.log 3) :
    Tendsto (fun m => tail m (Real.exp (-(1/τ)))) atTop (𝓝 0) := by
  let x := Real.exp (-(1/τ))
  have hx : 0 < x := Real.exp_pos _
  have hu : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he : 3*x ≠ 1 := by
    intro ha
    rcases lt_or_gt_of_ne h with h|h
    · have hw : wrong 1 0 x := Or.inl ⟨ha.ge,by decide⟩
      exact (by decide : ¬(1:ℕ) ≤ 0) ((cool hτ h).mp hw)
    · have hw : wrong 0 1 x := Or.inr ⟨ha.le,by decide⟩
      exact (by decide : ¬(1:ℕ) ≤ 0) ((hot hτ h).mp hw)
  have hr : 0 ≤ rate x := by unfold rate; positivity
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one hr (rate_lt hx.le he)).const_mul (2:ℝ)
  rw [mul_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun m => (bound m hx hu).1) (fun m => (bound m hx hu).2)

/-- Normalized mass of a set of Hamming layers in the original temperature
notation of Section 5. -/
def fraction (m : ℕ) (τ : ℝ) (A : ℕ → Prop) [DecidablePred A] :=
  (∑ w ∈ range (4*m+1), if A w then spikeBoltzmannWeight (4*m) τ w else 0) /
    ∑ w ∈ range (4*m+1), spikeBoltzmannWeight (4*m) τ w

/-- Above the critical temperature the chance of a weight at or below
the spike vanishes under the full Boltzmann distribution. -/
theorem above (hτ : 0 < τ) (h : 1 / Real.log 3 < τ) :
    Tendsto (fun m => fraction m τ (fun w => w ≤ m)) atTop (𝓝 0) := by
  simpa only [fraction,tail,hot hτ h,layer_eq] using concentration hτ h.ne'

/-- Below the critical temperature the chance of a weight at or above
the spike vanishes under the full Boltzmann distribution. -/
theorem below (hτ : 0 < τ) (h : τ < 1 / Real.log 3) :
    Tendsto (fun m => fraction m τ (fun w => m ≤ w)) atTop (𝓝 0) := by
  simpa only [fraction,tail,cool hτ h,layer_eq] using concentration hτ h.ne

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike.Equilibrium
