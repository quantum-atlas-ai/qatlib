/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeAdiabatic
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeOutput

@[expose] public section

/-!
# The quantum sweep and readout of the three-local simulation

The quantum-output and polynomial sweep-cost conclusions of
[AharonovEtAl2007Adiabatic], Theorem 3.15, printed pp. 17 and 20,
hold for the actual identity-padded path with the printed penalty.
The duration uses the corrected inverse-time affine estimate.
-/

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- One physical sweep of the prescribed three-local path prepares the
original final circuit output after tracing out the clock. Its actual
time-energy cost is polynomial in length and inverse capped accuracy. -/
theorem source_three_padded_simulation {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) (hwidth : n ≤ 2 * L) :
    let e := min ε (1 / 96)
    let p := e / 4
    let M := ⌈2 * (L : ℝ) / e⌉₊
    let J := (p ^ 2)⁻¹ * (M : ℝ) ^ 6
    let T := 3760128 * (M : ℝ) ^ 8 / p
    ∃ hM : 2 ≤ M,
      0 < T ∧
      StateClose (partialTrace (ketDensity (sourceThreeEvolution n M hM (padGates gates L) J T)))
        (alpha gates L) ε ∧
      T * sSup ((fun s : ℝ => ‖(sourcePathThree n M hM (padGates gates L) J s).mat‖) '' Set.Icc 0 1) ≤
        (18800640 * 64 * (3 : ℝ) ^ 15) * (L : ℝ) ^ 15 / e ^ 18 := by
  intro e p M J T
  obtain ⟨hM, χ, hχ, hRead⟩ := source_three_readout_from_sweep hL gates ε hε hwidth
  have he : 0 < e := lt_min hε (by norm_num)
  have heMax : e ≤ 1 / 96 := min_le_right _ _
  have he₁ : e ≤ 1 := heMax.trans (by norm_num)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpBound : p ≤ 1 / 4 := by dsimp only [p]; linarith
  have hLr : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hMnat : 0 < M := (by decide : 0 < 2).trans_le hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hMnat
  have hTpos : 0 < T := by dsimp only [T]; positivity
  have hceil : 2 * (L : ℝ) / e ≤ (M : ℝ) := Nat.le_ceil _
  have hLM : L ≤ M := by
    have h := mul_le_mul_of_nonneg_left he₁ (show 0 ≤ (L : ℝ) by positivity)
    have hle : (L : ℝ) ≤ 2 * (L : ℝ) / e := (le_div_iff₀ he).2 (by linarith only [h, hLr])
    exact_mod_cast hle.trans hceil
  have hwidth' : n ≤ 2 * M := hwidth.trans (Nat.mul_le_mul_left 2 hLM)
  have hLarge : 384 ≤ (M : ℝ) := by
    apply le_trans ?_ hceil
    apply (le_div_iff₀ he).2
    linarith only [heMax, hLr]
  have hSize : 200 * p ^ 2 ≤ (M : ℝ) := by
    have hsq := (sq_le_sq₀ hp.le (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hpBound
    nlinarith only [hLarge, hsq]
  have hPhysics : PhaseClose (sourceThreeEvolution n M hM (padGates gates L) J T) χ p :=
    source_three_adiabatic_error hM (padGates gates L) p p T hp hp hwidth' hSize le_rfl χ hχ
  refine ⟨hM, hTpos, hRead T hPhysics, ?_⟩
  have hMbound : (M : ℝ) ≤ 3 * (L : ℝ) / e := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (L : ℝ) / e)).le
    have hOne : 1 ≤ (L : ℝ) / e := (le_div_iff₀ he).2 (by linarith)
    change (⌈2 * (L : ℝ) / e⌉₊ : ℝ) ≤ _
    linarith only [hc, hOne, show 2 * (L : ℝ) / e = 2 * ((L : ℝ) / e) by ring,
      show 3 * (L : ℝ) / e = 3 * ((L : ℝ) / e) by ring]
  calc
    _ ≤ 5 * T * (p ^ 2)⁻¹ * (M : ℝ) ^ 7 :=
      source_three_printed_time_energy hM (padGates gates L) p T hp
        (hpBound.trans (by norm_num)) hTpos.le hwidth'
    _ = (18800640 * 64) * (M : ℝ) ^ 15 / e ^ 3 := by
      dsimp only [T, p]
      field_simp [he.ne']
      ring
    _ ≤ (18800640 * 64) * (3 * (L : ℝ) / e) ^ 15 / e ^ 3 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMbound 15) (by norm_num))
        (pow_nonneg he.le 3)
    _ = _ := by
      field_simp [he.ne']

end Qatlib.Papers.AdiabEquiv04.MainResults
