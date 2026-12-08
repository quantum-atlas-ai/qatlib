/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeSpectral
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Output transport for the three-local adiabatic simulation

[AharonovEtAl2007Adiabatic], Lemma 3.10 and Theorem 3.15, printed
pp. 15 and 20, combine the error to the final three-local ground
state with that ground state's history error. Discarding the clock
then gives the original circuit output in trace distance.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The coordinate distance equals the norm of the difference in Euclidean space. -/
private theorem coord_l2_eq {ι : Type} [Fintype ι] (x y : Vector ι) :
    l2Dist x y = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι) - WithLp.toLp 2 y‖ := by
  rw [← WithLp.toLp_sub]
  simp [l2Dist, EuclideanSpace.norm_eq, normSq, Complex.normSq_eq_norm_sq]

/-- Coordinate Euclidean distance is symmetric. -/
private theorem coord_l2_symm {ι : Type} [Fintype ι] (x y : Vector ι) :
    l2Dist x y = l2Dist y x := by
  rw [coord_l2_eq, coord_l2_eq, norm_sub_rev]

/-- The distance to a third vector is bounded by the sum through an intermediate vector. -/
private theorem coord_l2_triangle {ι : Type} [Fintype ι] (x y z : Vector ι) :
    l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  let X : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let Y : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  let Z : EuclideanSpace ℂ ι := WithLp.toLp 2 z
  rw [coord_l2_eq, coord_l2_eq, coord_l2_eq]
  change ‖X - Z‖ ≤ ‖X - Y‖ + ‖Y - Z‖
  simpa only [sub_add_sub_cancel] using norm_add_le (X - Y) (Y - Z)

/-- Euclidean distance is unchanged by multiplying both vectors by the same unit phase. -/
private theorem coord_l2_phase {ι : Type} [Fintype ι] (x y : Vector ι)
    (z : ℂ) (hz : Complex.normSq z = 1) : l2Dist (z • x) (z • y) = l2Dist x y := by
  have hn : ‖z‖ = 1 := by rw [Complex.norm_def, hz, Real.sqrt_one]
  rw [coord_l2_eq, coord_l2_eq, WithLp.toLp_smul, WithLp.toLp_smul, ← smul_sub, norm_smul, hn,
    one_mul]

/-- Errors between independently phase-aligned vectors add along a chain of states. -/
theorem phase_close_add {ι : Type} [Fintype ι] (x y z : Vector ι) (a b : ℝ)
    (hxy : PhaseClose x y a) (hyz : PhaseClose y z b) : PhaseClose x z (a + b) := by
  obtain ⟨c, hc, hxy⟩ := hxy
  obtain ⟨d, hd, hyz⟩ := hyz
  refine ⟨d * c, by rw [Complex.normSq_mul, hd, hc, one_mul], ?_⟩
  rw [← smul_smul]
  have ht := coord_l2_triangle (d • (c • x)) (d • y) z
  rw [coord_l2_phase _ _ d hd] at ht
  exact ht.trans (add_le_add hxy hyz)

/-- The pure-state density of a phase-adjusted normalized output is unchanged. -/
private theorem density_phase_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : Vector ι) (z : ℂ) (hz : Complex.normSq z = 1) :
    ketDensity (z • u) = ketDensity u := by
  have hz' : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  ext i j
  simp only [ketDensity, Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (star z * z) * (u i * star (u j)) := by ring
    _ = _ := by rw [hz', one_mul]

/-- The padding step applies to phase-adjusted vector error, while the
physical vector itself is used for the output density. -/
theorem phase_close_padded_readout {n L : ℕ} (gates : GateSeq n) (ε : ℝ) (hε : 0 < ε)
    (ψ : Vector (TotalBasis n ⌈2 * (L : ℝ) / ε⌉₊)) (hψ : IsNormalized ψ)
    (h : PhaseClose ψ (historyState (L := ⌈2 * (L : ℝ) / ε⌉₊) (padGates gates L)) (ε / 2)) :
    StateClose (partialTrace (ketDensity ψ)) (alpha gates L) ε := by
  obtain ⟨z, hz, hdist⟩ := h
  have hn : IsNormalized (z • ψ) := by
    simpa only [IsNormalized, normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, hz, one_mul]
      using hψ
  have hread := padded_prepared_state_readout gates ε hε (z • ψ) hn hdist
  rwa [density_phase_eq ψ z hz] at hread

/-- With the original penalty on the identity-padded circuit, it suffices to
prepare one of the final three-local ground vectors to a quarter of the readout
budget. The ground vector and its error to the ideal history are obtained
from the actual source Hamiltonian. -/
theorem source_three_endpoint_readout {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) (hwidth : n ≤ 2 * L) :
    let e := min ε (1 / 96)
    let p := e / 4
    let M := ⌈2 * (L : ℝ) / e⌉₊
    let J := (p ^ 2)⁻¹ * (M : ℝ) ^ 6
    ∃ (hM : 2 ≤ M) (χ : Vector (TotalBasis n M)),
      IsGroundVector (sourcePathThree n M hM (padGates gates L) J 1) χ ∧
      ∀ ψ : Vector (TotalBasis n M), IsNormalized ψ → PhaseClose ψ χ p →
        StateClose (partialTrace (ketDensity ψ)) (alpha gates L) ε := by
  intro e p M J
  have he : 0 < e := lt_min hε (by norm_num)
  have heMax : e ≤ 1 / 96 := min_le_right _ _
  have heOne : e ≤ 1 := heMax.trans (by norm_num)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpMax : p ≤ 1 / 4 := by dsimp only [p]; linarith
  have hLr : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hceil : 2 * (L : ℝ) / e ≤ (M : ℝ) := Nat.le_ceil _
  have hLM : L ≤ M := by
    have hm : (L : ℝ) ≤ 2 * (L : ℝ) / e := by
      apply (le_div_iff₀ he).2
      have h := mul_le_mul_of_nonneg_left heOne (show 0 ≤ (L : ℝ) by positivity)
      nlinarith only [h, hLr]
    exact_mod_cast hm.trans hceil
  have hM : 2 ≤ M := hL.trans hLM
  have hLarge : 384 ≤ (M : ℝ) := by
    apply le_trans ?_ hceil
    apply (le_div_iff₀ he).2
    linarith only [heMax, hLr]
  have hSize : 16 * p ^ 2 ≤ (M : ℝ) := by
    have hs := (sq_le_sq₀ hp.le (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hpMax
    nlinarith only [hs, hLarge]
  have hwidth' : n ≤ 2 * M := hwidth.trans (Nat.mul_le_mul_left 2 hLM)
  obtain ⟨χ, z, hχ, hz, hdist⟩ :=
    source_three_final_error hM (padGates gates L) p hp hwidth' hSize hLarge
  refine ⟨hM, χ, hχ, fun ψ hψ hPrep => ?_⟩
  let η := historyState (L := M) (padGates gates L)
  have hEnd : PhaseClose χ η p := by
    refine ⟨z, hz, ?_⟩
    rw [coord_l2_symm]
    exact hdist
  obtain ⟨w, hw, hTotal⟩ := phase_close_add ψ χ η p p hPrep hEnd
  have hErr : p + p = e / 2 := by dsimp only [p]; ring
  rw [hErr] at hTotal
  obtain ⟨hHerm, hRead⟩ := phase_close_padded_readout gates e he ψ hψ ⟨w, hw, hTotal⟩
  exact ⟨hHerm, hRead.trans (min_le_left ε (1 / 96))⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
