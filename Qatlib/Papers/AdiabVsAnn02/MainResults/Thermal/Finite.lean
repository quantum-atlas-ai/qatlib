/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Branches
public import Qatlib.Papers.AdiabVsAnn02.MainResults.EnergyRemainders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact finite weights at the physical temperature

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Multiplicity

/-- Physical temperature in terms of the scaled parameter a. -/
def bath (a : ℝ) (n : ℕ) := a*(n:ℝ)^2/8

/-- The fraction of ones in a layer. -/
def fraction (n w : ℕ) := (w:ℝ)/n

/-- Gibbs weight of the entire layer, including its multiplicity. -/
def weight (a : ℝ) (n w : ℕ) := boltzmannWeight n (cost13 3 n) (bath a n) w

/-- Partition function over all Hamming layers. -/
def partition (a : ℝ) (n : ℕ) := ∑ w ∈ range (n+1), weight a n w

/-- Probability of a layer in the full Gibbs distribution. -/
def share (a : ℝ) (n w : ℕ) := weight a n w/partition a n

/-- Scale the exact finite free energy of Eq. (29) by the leading
factor in Eq. (30). -/
def finiteEnergy (a : ℝ) (n w : ℕ) :=
  level n w (bath a n) (cost13 3 n w)/((n:ℝ)/2)^3

/-- All Hamming layers give admissible fractions. -/
theorem fraction_mem (hn : 0 < n) (hw : i ≤ n) : fraction n i ∈ Set.Icc (0:ℝ) 1 := by
  unfold fraction
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hw)⟩

/-- Every existing layer has strictly positive weight. -/
theorem weight_pos (a : ℝ) (hw : i ≤ n) : 0 < weight a n i := by
  have hh := Nat.choose_pos hw
  unfold weight boltzmannWeight
  positivity

/-- Each denominator dominates any one of its terms. -/
theorem weight_le (a : ℝ) (hw : i ≤ n) : weight a n i ≤ partition a n :=
  single_le_sum (f := weight a n) (fun _ hj =>
    (weight_pos a (Nat.le_of_lt_succ (mem_range.mp hj))).le)
    (mem_range.mpr (Nat.lt_succ_of_le hw))

/-- The denominator of the probabilities is positive. -/
theorem partition_pos (a : ℝ) (n : ℕ) : 0 < partition a n :=
  lt_of_lt_of_le (weight_pos a (Nat.zero_le n)) (weight_le a (Nat.zero_le n))

/-- The layer probabilities carry unit total mass. -/
theorem normalized (a : ℝ) (n : ℕ) : ∑ i ∈ range (n+1), share a n i = 1 := by
  rw [show share a n = fun i => weight a n i/partition a n by rfl,← sum_div]
  exact div_self (partition_pos a n).ne'

/-- Exponential representation at the temperature used in Figure 4. -/
theorem weight_eq (ha : 0 < a) (hn : 0 < n) (hw : i ≤ n) :
    weight a n i = exp (-(n:ℝ)*finiteEnergy a n i/a) := by
  have hh : 0 < bath a n := by unfold bath;positivity
  rw [weight,boltzmannWeight,← level_eq hw hh]
  congr 1
  unfold finiteEnergy bath
  field_simp
  ring

/-- A uniform finite-size correction tends to zero after the natural
rescaling, even though an absolute order n² error need not hold. -/
theorem finite_bound (ha : 0 ≤ a) (hn : 0 < n) (hw : i ≤ n) :
    |finiteEnergy a n i-freeEnergySym 3 a (fraction n i)| ≤
      (20+a*log ((n:ℝ)+1))/n := by
  have he : finiteEnergy a n i-freeEnergySym 3 a (fraction n i) =
      symmetricError 3 n i a/((n:ℝ)/2)^3 := by
    unfold finiteEnergy fraction symmetricError bath
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos (show 0 < ((n:ℝ)/2)^3 by positivity)]
  apply (div_le_div_of_nonneg_right (symmetric_bound 3 hn hw ha) (by positivity)).trans_eq
  push_cast
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
