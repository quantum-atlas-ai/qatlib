/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.CutEdge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform projected bounds for every auxiliary vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- The full cost controls the trial mass. -/
theorem positive_ge (hs : 0 < σ) (hn : 1 ≤ n) (a : ℝ) (f : ℕ → ℝ) :
    mass₁ n f ≤ positiveCost n σ a f :=
  (mass_le hs hn a f).trans (le_add_of_nonneg_right (kinetic_nonneg hs n f))

/-- The covering weights for the trial grid simultaneously control every cutoff. -/
theorem cut_field (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ n in U, ∃ c, (trialGrid n σ hs).Covers (time a) (shiftBy (time a)) c ∧
      ∀ f, weighted n c (cut n σ ε f) ≤ (1+ε)^2*weighted n (shiftedField n σ a) f := by
  filter_upwards [uniform hU hs a (1/ε) he (spacing_zero hU σ),
    (eventually_ge_atTop 1).filter_mono hU] with n hh hn
  obtain ⟨c,hc,ht⟩ := (trialGrid n σ hs).maximal (shift_high (time a))
  refine ⟨c,hc,fun f => ?_⟩
  rw [weighted,weighted,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hm := Nat.le_of_lt_succ (mem_range.mp hi)
  have hu : 1 ≤ shiftedField n σ a i := by
    linarith only [shifted_ge hs hn hm a,sq_nonneg (location n σ i)]
  have hp := zero_le_one.trans hu
  by_cases hx : |location n σ i| ≤ 1/ε
  · obtain ⟨y,hy,hz⟩ := ht i
    rw [trial_node] at hy
    have hb := (abs_le.mp ((hh i hm hx).2 y hy)).1
    have hv : c i ≤ (1+ε)^2*shiftedField n σ a i := by
      linarith only [hb,hz,le_mul_of_one_le_right he.le hu,mul_nonneg (sq_nonneg ε) hp,he]
    rw [cut,mul_pow,← mul_assoc ((1+ε)^2)]
    obtain ⟨h₁,h₂⟩ := tent_unit he.le (location n σ i)
    exact mul_le_mul hv (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h₁ h₂))
      (by positivity) (mul_nonneg (sq_nonneg _) hp)
  rw [cut_zero he (le_of_not_ge hx),zero_pow (by decide),mul_zero]
  positivity

/-- The projected kinetic energy has the same relative error plus a small mass term. -/
theorem cut_kinetic (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ f, kineticRate/spacing n σ^2*jumps n (cut n σ ε f) ≤
      (1+ε)^2*kinetic n σ f+(1+ε)*kineticRate*ε*mass₁ n f := by
  have hv := kinetic_pos
  have ht : 0 < 1+ε := by positivity
  have hh := spacing_zero hU σ
  filter_upwards [uniform hU hs 0 (1/ε+1) (div_pos (mul_pos he hv) ht) hh,
    hh.eventually (gt_mem_nhds zero_lt_one)] with n hn hm f
  have h (i : ℕ) (hi : i ∈ range n) (hr : |location n σ i| ≤ 1/ε+1) :
      kineticRate ≤ (1+ε)*intensity n i := by
    have ht' := (abs_le.mp (hn i (mem_range.mp hi).le hr).1).1
    rw [← neg_div,div_le_iff₀ ht] at ht'
    linarith only [ht']
  have hk := sum_le_sum (s := range n) fun i hi => cut_edge hs he hm.le (h i hi) f
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hk
  refine hk.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  rw [mass₁,sum_range_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
