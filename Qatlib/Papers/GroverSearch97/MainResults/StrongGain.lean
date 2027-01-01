/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch97.MainResults.Inversion
public import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite-size correction to the gain in a Grover step

Section 4 of [Grover1997] estimates a gain of twice the common unmarked amplitude.
The exact shortfall is twice the sum of the two amplitudes divided by the database
size. For a normalized positive symmetric input below the marked threshold, the
stronger lower bound in that section holds on registers of at least three qubits.
The four-state example in `Corrections` shows why the size matters.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch97.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.KnownCount

/-- In the actual two-amplitude update the approximation `2 * l` overstates the
marked gain by exactly `2 * (k + l) / N`, even for a perfectly normalized state. -/
theorem exact_gain_deficit (n : ℕ) (k l : ℝ) :
    2 * l - (distinguishedAfter (2 ^ n) (-k) l - k) =
      2 * (k + l) / (2 ^ n : ℝ) := by
  rw [Qatlib.Papers.GroverSearch96.MainResults.gain_formula]
  ring

/-- With one distinguished address there are only `N - 1` ordinary terms. Keeping
the printed ordinary amplitude loses exactly `C² / N` of the mass in Figure 2. -/
theorem figure_two_mass (n : ℕ) (C : ℝ) (hC : C ^ 2 ≤ 1) :
    twoAmplitudeMass (2 ^ n) (-Real.sqrt (1 - C ^ 2)) (C / Real.sqrt (2 ^ n : ℝ)) =
      1 - C ^ 2 / (2 ^ n : ℝ) := by
  rw [twoAmplitudeMass, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hC), div_pow,
    Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- The corrected distinguished amplitude restores normalization before the diffusion.
Both signs have the same mass. -/
theorem figure_two_normalized (n : ℕ) (w : Reg n) (C : ℝ) (hC : C ^ 2 ≤ 1) :
    let a := Real.sqrt (1 - C ^ 2 + C ^ 2 / (2 ^ n : ℝ))
    let b := C / Real.sqrt (2 ^ n : ℝ)
    Normalized (MarkedVector {w} (a : ℂ) (b : ℂ)) ∧
      Normalized (MarkedVector {w} ((-a : ℝ) : ℂ) (b : ℂ)) := by
  have hp : 0 ≤ 1 - C ^ 2 + C ^ 2 / (2 ^ n : ℝ) :=
    add_nonneg (sub_nonneg.mpr hC) (by positivity)
  simp only [Qatlib.Papers.GroverSearch96.MainResults.normalized_singleton_real_iff,
    twoAmplitudeMass, neg_sq, Real.sq_sqrt hp, div_pow, Real.sq_sqrt (by positivity :
      (0 : ℝ) ≤ 2 ^ n), Nat.cast_pow, Nat.cast_ofNat, and_self]
  field_simp
  ring

private theorem strong_gain_inequality {N k l : ℝ} (hN : 8 ≤ N) (hk0 : 0 < k)
    (hk : k < 1 / Real.sqrt 2) (hl : 0 < l) (hmass : k ^ 2 + (N - 1) * l ^ 2 = 1) :
    1 / Real.sqrt (2 * N) < 2 * ((N - 1) * l - k) / N := by
  have hpos : 0 < N := by linarith
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hpos
  have hs := Real.sq_sqrt hpos.le
  have hbound : Real.sqrt N ≤ N / 2 := by
    apply (sq_le_sq₀ hroot.le (by positivity)).mp
    nlinarith
  have hgap : (1 + Real.sqrt N / 2) ^ 2 ≤ N - 1 := by nlinarith
  let r := 1 / Real.sqrt 2
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    unfold r
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hk2 : k ^ 2 < 1 / 2 := (sq_lt_sq₀ hk0.le hr.le).mpr hk |>.trans_eq hr2
  have hrest : 1 / 2 < (N - 1) * l ^ 2 := by linarith
  have hcomparison : r * (1 + Real.sqrt N / 2) < (N - 1) * l := by
    have hp : 0 < N - 1 := by linarith
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hr2, mul_pow]
    nlinarith only [hgap, mul_lt_mul_of_pos_left hrest hp]
  calc
    _ = r * Real.sqrt N / N := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      unfold r
      field_simp
      nlinarith
    _ < _ := (div_lt_div_iff_of_pos_right hpos).mpr (by
      change k < r at hk
      linarith)

/-- On at least eight addresses, a positive normalized symmetric input below
the marked threshold gains strictly more than `1 / √(2N)` in one physical step.
The ordinary amplitudes remain positive. See [Grover1997], Section 4. -/
theorem strong_gain_step (n : ℕ) (hn : 3 ≤ n) (w : Reg n) (k l : ℝ)
    (hk0 : 0 < k) (hk : k < 1 / Real.sqrt 2) (hl : 0 < l)
    (hnorm : Normalized (MarkedVector {w} (k : ℂ) (l : ℂ))) :
    ∃ a b : ℝ, Run (SetOracle {w}) (GroverStep (Reg n))
        (MarkedVector {w} (k : ℂ) (l : ℂ)) = MarkedVector {w} (a : ℂ) (b : ℂ) ∧
      0 < b ∧ 1 / Real.sqrt (2 * (2 : ℝ) ^ n) < a - k ∧
      a - k = 2 * l - 2 * (k + l) / (2 ^ n : ℝ) := by
  have hmass := (Qatlib.Papers.GroverSearch96.MainResults.normalized_singleton_real_iff
    n w k l).mp hnorm
  simp only [twoAmplitudeMass, Nat.cast_pow, Nat.cast_ofNat] at hmass
  have hN : (8 : ℝ) ≤ 2 ^ n := by
    calc
      8 = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  refine ⟨_, _, source_exact_amplitude_update n w k l,
    (Qatlib.Papers.GroverSearch96.MainResults.theorem3_markedRegister
      n hn w k l hk0 hk hl hnorm).2, ?_, ?_⟩
  · apply (strong_gain_inequality hN hk0 hk hl hmass).trans_eq
    rw [Qatlib.Papers.GroverSearch96.MainResults.gain_formula]
    field_simp
    ring
  · linarith [exact_gain_deficit n k l]

end Qatlib.Papers.GroverSearch97.MainResults
