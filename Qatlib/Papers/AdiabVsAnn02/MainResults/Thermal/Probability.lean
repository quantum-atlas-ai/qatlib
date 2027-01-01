/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Separated
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exponential concentration of the true Gibbs layer distribution

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open scoped Classical
variable {S : Set ℝ}

/-- Sum of all layer probabilities in a region of normalized weights. -/
def mass (a : ℝ) (n : ℕ) (S : Set ℝ) :=
  ∑ i ∈ range (n+1), if fraction n i ∈ S then share a n i else 0

/-- Total mass of all Hamming fractions is one. -/
theorem mass_all (a : ℝ) (n : ℕ) : mass a n Set.univ = 1 := by
  simpa [mass] using normalized a n

/-- Nonnegativity includes empty sets and boundary layers. -/
theorem mass_nonneg (a : ℝ) (n : ℕ) (S : Set ℝ) : 0 ≤ mass a n S := by
  apply sum_nonneg
  intro i hi
  split
  · exact div_nonneg (weight_pos a (Nat.le_of_lt_succ (mem_range.mp hi))).le
      (partition_pos a n).le
  exact le_rfl

/-- Absorb the number n+1 of layers into half the decay exponent. -/
theorem absorb (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*exp (-(n:ℝ)*r) ≤ exp (-(n:ℝ)*(r/2)) := by
  filter_upwards [eventually_gt_atTop 0,log_limit.eventually (gt_mem_nhds
    (half_pos hr))] with n hn hv
  change log ((n:ℝ)+1)/n < r/2 at hv
  rw [div_lt_iff₀ (by positivity)] at hv
  conv_lhs => lhs;rw [← exp_log (show 0 < (n:ℝ)+1 by positivity)]
  rw [← exp_add,exp_le_exp]
  linarith only [hv]

/-- Exponential suppression of the total mass in any compact set of
physical fractions avoiding the minimizing set of Eq. (31). -/
theorem concentration (ha : 0 < a) (hc : IsCompact S) (hs : S ⊆ Set.Icc (0:ℝ) 1)
    (hn : ∀ y ∈ S, ¬ Winner a y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, mass a n S ≤ exp (-(n:ℝ)*r) := by
  obtain ⟨r,hr,hv⟩ := layer_decay ha hc hs hn
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hv,absorb hr] with n hu hh
  apply le_trans _ hh
  have he : ((n:ℝ)+1)*exp (-(n:ℝ)*r) = ∑ _i ∈ range (n+1), exp (-(n:ℝ)*r) := by simp
  rw [he,mass]
  apply sum_le_sum
  intro i hi
  split
  · exact hu i (Nat.le_of_lt_succ (mem_range.mp hi)) (by assumption)
  exact (exp_pos _).le

/-- In particular the excluded probability tends to zero. -/
theorem concentrate_limit (ha : 0 < a) (hc : IsCompact S) (hs : S ⊆ Set.Icc (0:ℝ) 1)
    (hn : ∀ y ∈ S, ¬ Winner a y) :
    Tendsto (fun n => mass a n S) atTop (𝓝 0) := by
  obtain ⟨r,hr,hv⟩ := concentration ha hc hs hn
  refine squeeze_zero' (Eventually.of_forall fun n => mass_nonneg _ n _) hv ?_
  have he : Tendsto (fun n : ℕ => (n:ℝ)*r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr
  simpa only [Function.comp_def,neg_mul] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
