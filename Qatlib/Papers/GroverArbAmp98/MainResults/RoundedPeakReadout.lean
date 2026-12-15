/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.PeakBounds
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Rounded measurement timing for arbitrary-amplitude Grover search

[BihamEtAl1999] derive the continuous peak of the marked probability from the
initial marked and unmarked means. Rounding the peak to the nearest step yields
a discrete loss controlled by the rotation angle. This module implements the
source's phase flip and inversion about the mean and states the bound for the
actual marked measurement of the resulting query word.

[Fixed source, pp. 2–4](https://arxiv.org/pdf/quant-ph/9807027v2#page=4).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics

namespace Qatlib.Papers.GroverArbAmp98.MainResults

variable {r m : ℕ}

/-- Place the marked and unmarked amplitude vectors in one search register. -/
def joinSearchAmps (x : Amps r m) : QState (Fin r ⊕ Fin m) :=
  Sum.elim x.1 x.2

/-- The marked-phase query used by the arbitrary-amplitude Grover iteration. -/
def arbitraryPhaseOracle (r m : ℕ) : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => (-1 : ℂ)) (fun _ => 1))

/-- The source inversion about the uniform mean. -/
def arbitraryDiffusion (r m : ℕ) : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
  Matrix.of fun i j => 2 * (((r + m : ℕ) : ℂ))⁻¹ - if i = j then 1 else 0

/-- A Grover update contains one marked-phase query and one diffusion macro. -/
def arbitraryIteration (r m : ℕ) : Circuit (Fin r ⊕ Fin m) :=
  [Step.query, Step.gate (arbitraryDiffusion r m)]

private theorem arbitrary_diffusion_apply (ψ : QState (Fin r ⊕ Fin m)) (i : Fin r ⊕ Fin m) :
    ApplyGate (arbitraryDiffusion r m) ψ i =
      2 * (((r + m : ℕ) : ℂ))⁻¹ * (∑ j, ψ j) - ψ i := by
  unfold ApplyGate arbitraryDiffusion
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The query-and-diffusion circuit implements the source's two amplitude recurrences. -/
theorem run_arbitrary_iteration (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) :
    Run (arbitraryPhaseOracle r m) (arbitraryIteration r m) (joinSearchAmps x) =
      joinSearchAmps (step x) := by
  simp only [arbitraryIteration, run_query, run_gate, run_nil, arbitraryPhaseOracle,
    applyGate_diagonal]
  funext i
  rw [arbitrary_diffusion_apply, Fintype.sum_sum_type]
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (m : ℂ) * ampAvg x.2 - (r : ℂ) * ampAvg x.1 =
      -(∑ i, x.1 i) + ∑ j, x.2 j := by
    unfold ampAvg
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hmC, mul_inv_cancel₀ hrC, one_mul, one_mul]
    ring
  cases i <;> simp [joinSearchAmps, step, idxC, hc, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Repeating the actual word follows the discrete amplitude orbit. -/
theorem run_arbitrary_iterations (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (t : ℕ) :
    Run (arbitraryPhaseOracle r m) (RepeatCircuit (arbitraryIteration r m) t)
      (joinSearchAmps x) = joinSearchAmps (orbit x t) := by
  have hshift (a : Amps r m) (k : ℕ) : orbit (step a) k = orbit a (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [orbit_succ, ih]
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [RepeatCircuit, run_append, run_arbitrary_iteration hr hm, ih, hshift]

/-- The event of observing any marked label in the search register. -/
def arbitraryMarkedEvent (r m : ℕ) : Finset (Fin r ⊕ Fin m) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The marked event has the same Born weight as the first component of the source orbit. -/
theorem joined_marked_probability (x : Amps r m) :
    MeasureProb (joinSearchAmps x) (arbitraryMarkedEvent r m) = probMarked x := by
  simp [MeasureProb, arbitraryMarkedEvent, BornProb, joinSearchAmps, probMarked,
    Complex.normSq_eq_norm_sq]

/-- Round a nonnegative peak time to a natural iteration count, with half-integers rounded up. -/
def roundedPeakSteps (t : ℝ) : ℕ := ⌊t + 1 / 2⌋₊

/-- The rounding error on the executable iteration count is at most half an iteration. -/
theorem rounded_peak_steps_error {t : ℝ} (ht : 0 ≤ t) :
    |(roundedPeakSteps t : ℝ) - t| ≤ 1 / 2 := by
  have hup := Nat.floor_le (show 0 ≤ t + 1 / 2 by linarith)
  have hlo := Nat.lt_floor_add_one (t + 1 / 2)
  unfold roundedPeakSteps
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem source_omega_pos (hr : 1 ≤ r) (hm : 1 ≤ m) : 0 < omega r m := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega : 0 < r)
  have hsum : (0 : ℝ) < ((r + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega : 0 < r + m)
  unfold omega
  exact Real.arccos_pos.2 (sub_lt_self _ (div_pos (by positivity) hsum))

/-- The actual rounded orbit loses at most `ΔP (1 − cos ω)` relative to the real peak. -/
theorem rounded_orbit_peak_guarantee (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (j : ℕ) :
    Pmax x - DeltaP x * (1 - Real.cos (omega r m)) ≤
      probMarked (orbit x (roundedPeakSteps (realPeakTime x j))) := by
  let τ := realPeakTime x j
  let t := roundedPeakSteps τ
  let ω := omega r m
  have hω : 0 < ω := source_omega_pos hr hm
  have hτ : 0 ≤ τ := by
    change 0 ≤ (((j : ℝ) + 1 / 2) * Real.pi - (hC x).arg / 2) / ω
    apply div_nonneg _ hω.le
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith [Complex.arg_le_pi (hC x), Real.pi_pos, mul_nonneg hj Real.pi_pos.le]
  have ht : |(t : ℝ) - τ| ≤ 1 / 2 := rounded_peak_steps_error hτ
  have hphase : 2 * ω * τ + (hC x).arg = (j : ℝ) * (2 * Real.pi) + Real.pi := by
    change 2 * ω * ((((j : ℝ) + 1 / 2) * Real.pi - (hC x).arg / 2) / ω) +
      (hC x).arg = _
    field_simp [hω.ne']
    ring
  have hcos : Real.cos (2 * ω * (t : ℝ) + (hC x).arg) =
      -Real.cos (2 * ω * ((t : ℝ) - τ)) := by
    rw [show 2 * ω * (t : ℝ) + (hC x).arg =
      (2 * ω * ((t : ℝ) - τ) + (j : ℝ) * (2 * Real.pi)) + Real.pi by linarith,
      Real.cos_add_pi, Real.cos_add_nat_mul_two_pi]
  have harg : |2 * ω * ((t : ℝ) - τ)| ≤ ω := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ω)]
    nlinarith [mul_le_mul_of_nonneg_left ht hω.le]
  have hcos_le : Real.cos ω ≤ Real.cos (2 * ω * ((t : ℝ) - τ)) := by
    rw [← Real.cos_abs (2 * ω * ((t : ℝ) - τ))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _) harg
  change Pmax x - DeltaP x * (1 - Real.cos ω) ≤ probMarked (orbit x t)
  rw [TwoMeasurements.probMarked_eq_phase r m hr hm, TwoMeasurements.successAt, hcos, Pmax_eq]
  nlinarith [mul_le_mul_of_nonneg_left hcos_le (DeltaP_nonneg x)]

/-- The selected discrete measurement has an explicit marked success guarantee and exactly
one oracle query and one diffusion macro per rounded step. -/
theorem rounded_peak_query_readout (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (j : ℕ) :
    let t := roundedPeakSteps (realPeakTime x j)
    let word := RepeatCircuit (arbitraryIteration r m) t
    Pmax x - DeltaP x * (2 * (r : ℝ) / ((r + m : ℕ) : ℝ)) ≤
      MeasureProb (Run (arbitraryPhaseOracle r m) word (joinSearchAmps x))
        (arbitraryMarkedEvent r m) ∧ QueryCount word = t ∧ GateCount word = t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [run_arbitrary_iterations hr hm, joined_marked_probability]
    have hb := rounded_orbit_peak_guarantee hr hm x j
    have hn : 0 < ((r + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega : 0 < r + m)
    have hratio : 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hn).2
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcos : Real.cos (omega r m) = 1 - 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) := by
      apply Real.cos_arccos
      · linarith
      · have hnonneg : 0 ≤ 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) := by positivity
        linarith
    rw [hcos, sub_sub_cancel] at hb
    exact hb
  · rw [queryCount_repeatCircuit]
    exact Nat.mul_one _
  · rw [gateCount_repeatCircuit]
    exact Nat.mul_one _

end Qatlib.Papers.GroverArbAmp98.MainResults
