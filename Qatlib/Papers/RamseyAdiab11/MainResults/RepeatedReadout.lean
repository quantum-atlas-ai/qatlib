/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Qatlib.Papers.RamseyAdiab11.MainResults.Threshold.SourceThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Repeated energy readout for the Ramsey optimization problem

The diagonal problem Hamiltonian of [GaitanClark2012], Eq. (4), assigns to each graph its
number of forbidden subgraphs. Repeated independent measurements can report the lowest energy
seen. The failure probability is the corresponding one-run failure probability raised to the
number of measurements. We give the rounded logarithmic run count from the discussion following
Eq. (5), conditional on the single-run energy law.

[Fixed arXiv edition](https://arxiv.org/abs/1103.1345v3)
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.RamseyAdiab11.MainResults.Threshold

namespace Qatlib.Papers.RamseyAdiab11.MainResults

/-- The lowest energy in a nonempty record of graph outcomes. -/
noncomputable def minimumEnergy {N runs : ℕ} (m n : ℕ) (hruns : 0 < runs)
    (outcomes : Fin runs → SimpleGraph (Fin N)) : ℕ :=
  (Finset.univ.image (fun i => h (outcomes i) m n)).min' <|
    Finset.image_nonempty.mpr ⟨⟨0, hruns⟩, Finset.mem_univ _⟩

/-- A graph outcome has energy at least the minimum over all graphs. -/
private theorem ground_le_cost {V : Type} [Fintype V] (m n : ℕ) (G : SimpleGraph V) :
    groundStateEnergy (V := V) m n ≤ h G m n := by
  classical
  have hmem : h G m n ∈ (Finset.univ : Finset (SimpleGraph V)).image (fun H => h H m n) :=
    Finset.mem_image.mpr ⟨G, Finset.mem_univ G, rfl⟩
  unfold groundStateEnergy
  exact Finset.min'_le _ _ hmem

/-- The minimum of the measured energies differs from the ground energy exactly when every
measurement has energy strictly above it. -/
theorem minimum_energy_failure_iff {N runs : ℕ} (m n : ℕ) (hruns : 0 < runs)
    (outcomes : Fin runs → SimpleGraph (Fin N)) :
    minimumEnergy m n hruns outcomes ≠ groundStateEnergy (V := Fin N) m n ↔
      ∀ i, groundStateEnergy (V := Fin N) m n < h (outcomes i) m n := by
  have hle :
      groundStateEnergy (V := Fin N) m n ≤ minimumEnergy m n hruns outcomes := by
    unfold minimumEnergy
    apply Finset.le_min'
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩
    exact ground_le_cost m n (outcomes i)
  calc
    _ ↔ groundStateEnergy (V := Fin N) m n < minimumEnergy m n hruns outcomes :=
      ⟨fun hne => lt_of_le_of_ne hle hne.symm, ne_of_gt⟩
    _ ↔ _ := by
      unfold minimumEnergy
      rw [Finset.lt_min'_iff]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hs i
        exact hs _ ⟨i, rfl⟩
      · rintro hs _ ⟨i, rfl⟩
        exact hs i

/-- A single draw fails if its graph energy lies above the ground energy. -/
noncomputable def energyFailureMass {N : ℕ} (p : FinDist (SimpleGraph (Fin N))) (m n : ℕ) : ℝ :=
  ∑ G ∈ Finset.univ.filter (fun G => groundStateEnergy (V := Fin N) m n < h G m n), p.prob G

/-- With independent graph outcomes, reporting their minimum energy fails with probability equal
to the one-run failure mass to the power of the number of runs. -/
theorem repeated_readout_failure {N runs : ℕ} (p : FinDist (SimpleGraph (Fin N))) (m n : ℕ)
    (hruns : 0 < runs) :
    p.probEvent (fun outcomes => minimumEnergy m n hruns outcomes ≠
      groundStateEnergy (V := Fin N) m n) = energyFailureMass p m n ^ runs := by
  classical
  unfold FinDist.probEvent energyFailureMass
  simp only [minimum_energy_failure_iff]
  have hp := p.probOf_subset_product
    (fun G => groundStateEnergy (V := Fin N) m n < h G m n) (Finset.univ : Finset (Fin runs))
  simpa using hp

/-- If each independent run has failure mass at most `ε`, the ceiling of
`log (1 - δ) / log ε` is a positive number of measurements with failure mass at most
`1 - δ`. The result assumes a single-run law and leaves its adiabatic error separate. -/
theorem repeated_readout_confidence {N : ℕ} (p : FinDist (SimpleGraph (Fin N))) (m n : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hfail : energyFailureMass p m n ≤ ε) :
    ∃ hruns : 0 < Nat.ceil (Real.log (1 - δ) / Real.log ε),
      p.probEvent (fun outcomes => minimumEnergy m n hruns outcomes ≠
        groundStateEnergy (V := Fin N) m n) ≤ 1 - δ := by
  have hlog : Real.log ε < 0 := Real.log_neg hε hε₁
  have hone : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hratio : 0 < Real.log (1 - δ) / Real.log ε :=
    div_pos_of_neg_of_neg (Real.log_neg hone (sub_lt_self _ hδ)) hlog
  refine ⟨Nat.ceil_pos.mpr hratio, ?_⟩
  rw [repeated_readout_failure]
  have hnonneg : 0 ≤ energyFailureMass p m n :=
    Finset.sum_nonneg (fun G _ => p.nonneg G)
  refine (pow_le_pow_left₀ hnonneg hfail _).trans ?_
  apply (Real.log_le_log_iff (pow_pos hε _) hone).mp
  rw [Real.log_pow]
  have hceil := mul_le_mul_of_nonpos_right (Nat.le_ceil (Real.log (1 - δ) / Real.log ε)) hlog.le
  rwa [div_mul_cancel₀ _ hlog.ne] at hceil

/-- In the confidence range of [GaitanClark2012], the rounded number of measurements is
less than twice the logarithmic ratio. -/
theorem repeated_readout_budget {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hconfidence : 1 - ε < δ) (hδ₁ : δ < 1) :
    (Nat.ceil (Real.log (1 - δ) / Real.log ε) : ℝ) <
      2 * (Real.log (1 - δ) / Real.log ε) := by
  have hlog : Real.log ε < 0 := Real.log_neg hε hε₁
  have hratio : 1 < Real.log (1 - δ) / Real.log ε := by
    rw [lt_div_iff_of_neg hlog, one_mul]
    exact Real.log_lt_log (sub_pos.mpr hδ₁) (by linarith)
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (1 - δ) / Real.log ε)
  linarith

end Qatlib.Papers.RamseyAdiab11.MainResults
