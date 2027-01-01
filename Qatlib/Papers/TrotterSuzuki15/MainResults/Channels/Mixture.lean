/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Insufficient
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One fixed state with infinitely many occupied components
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- The unnormalized amplitude of the nth packet. With width
(n+1)⁻⁴, sixth-power decay leaves all three first generator
images square-summable. -/
def weight (n : ℕ) : ℝ := 1 / resolution n^6

/-- Every component has strictly positive amplitude. -/
theorem weight_pos (n : ℕ) : 0 < weight n := by
  have := zero_lt_one.trans_le (resolution_ge n)
  unfold weight
  positivity

/-- The square-summability estimate used for both the state and
its first generator images. -/
theorem envelope (f : ℕ → Ambient) {B : ℝ}
    (h : ∀ n, ‖f n‖ ≤ B/resolution n^2) : Memℓp f 2 := by
  have hs : Summable (fun n : ℕ => 1/resolution n^4) := by
    simpa only [resolution,Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4))
  apply memℓp_gen
  have hp := hs.mul_left (B^2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp
  have he : (2:ENNReal).toReal = 2 := by norm_num
  rw [he,Real.rpow_two]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h n) 2).trans_eq (by
    rw [div_pow,← pow_mul];norm_num [div_eq_mul_inv])

/-- The component input at each width. -/
def peakState (n : ℕ) := inputState (pos n) (small n)

/-- A single fixed vector with all infinitely many peaks,
before normalization. -/
def raw : Space :=
  ⟨fun n => (weight n:ℂ) • peakState n,envelope _ (B := 1) fun n => by
    have hp := zero_lt_one.trans_le (resolution_ge n)
    rw [norm_smul,peakState,state_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (weight_pos n).le,weight]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (resolution_ge n) (by decide : 2 ≤ 6))⟩

/-- The zeroth component alone has norm one. -/
theorem raw_norm : 1 ≤ ‖raw‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) raw 0
  change ‖(weight 0:ℂ) • peakState 0‖ ≤ _ at h
  rw [norm_smul,peakState,state_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (weight_pos 0).le] at h
  simpa [weight,resolution] using h

/-- A fixed normalized input, independent even of the
requested precision and the formula order. -/
def mixture : Space := ((‖raw‖:ℂ)⁻¹) • raw

/-- Exact scalar in front of the nth normalized packet. -/
def amplitude (n : ℕ) : ℝ := weight n / ‖raw‖

/-- Each amplitude is positive and no larger than its original weight. -/
theorem amplitude_range (n : ℕ) : 0 < amplitude n ∧ amplitude n ≤ weight n := by
  exact ⟨div_pos (weight_pos n) (zero_lt_one.trans_le raw_norm),
    div_le_self (weight_pos n).le raw_norm⟩

/-- The same initial state is normalized for every later
choice of precision. -/
theorem mixture_norm : ‖mixture‖ = 1 := by
  have h := zero_lt_one.trans_le raw_norm
  rw [mixture,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.le,inv_mul_cancel₀ h.ne']

/-- Exact projection of the one fixed state onto channel n. -/
theorem mixture_eval (n : ℕ) : mixture n = (amplitude n:ℂ) • peakState n := by
  change ((‖raw‖:ℂ)⁻¹) • ((weight n:ℂ) • peakState n) = _
  rw [← mul_smul,amplitude,Complex.ofReal_div,div_eq_inv_mul]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
