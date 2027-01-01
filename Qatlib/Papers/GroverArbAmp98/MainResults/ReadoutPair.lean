/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
public import Qatlib.Papers.GroverArbAmp98.MainResults.RoundedPeakReadout
public import Qatlib.Papers.GroverArbAmp98.MainResults.DiscreteReadout

@[expose] public section

/-!
# Two integer experiments on the arbitrary-amplitude search orbit

We use the actual marked probability of the circuit, with independently
prepared trials. The starting time is arbitrary and integral, and may be
zero. The second experiment uses the neighboring integers of the desired
half-period. When that period is integral the schedule is deterministic.
See arXiv:quant-ph/9807027v2, Equations (6) and (17), pp. 4–5.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {r m : ℕ}

/-- The success probability has angular frequency twice the amplitude frequency. -/
def frequency (r m : ℕ) : ℝ := 2 * omega r m

/-- The frequency is in the range required by the two-point schedule. -/
theorem frequency_range (hr : 1 ≤ r) (hrm : r ≤ m) :
    frequency r m ∈ Set.Ioc (0 : ℝ) Real.pi ∧
    Real.cos (omega r m) = 1 - 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) := by
  have hN : 0 < ((r + m : ℕ) : ℝ) := by positivity
  have hR : 0 < (r : ℝ) := by positivity
  have hA : 0 < 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) := by positivity
  have hB : 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast (by omega : 2 * r ≤ r + m)
  have hp : 0 < omega r m := Real.arccos_pos.mpr (by linarith)
  have hu : omega r m ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  exact ⟨⟨by unfold frequency; linarith, by unfold frequency; linarith⟩,
    Real.cos_arccos (by linarith) (by linarith)⟩

/-- The larger integer gap is at most `π√(N/r)/4 + 1`.
The starting time and the cost of preparation are separate. -/
theorem gap_bound (hr : 1 ≤ r) (hrm : r ≤ m) :
    ((lower (frequency r m) + 1 : ℕ) : ℝ) ≤
      Real.pi / 4 * Real.sqrt (((r + m : ℕ) : ℝ) / r) + 1 := by
  obtain ⟨hd,hcos⟩ := frequency_range hr hrm
  have hN : 0 < ((r + m : ℕ) : ℝ) := by positivity
  have hR : 0 < (r : ℝ) := by positivity
  let z := (r : ℝ) / ((r + m : ℕ) : ℝ)
  have hz : 0 < z := div_pos hR hN
  have hl : 2 * Real.sqrt z ≤ omega r m := by
    have hb := Real.one_sub_sq_div_two_le_cos (x := omega r m)
    have hp : 0 < omega r m := by have := hd.1; unfold frequency at this; linarith
    have he : Real.cos (omega r m) = 1 - 2 * z := by unfold z; rw [hcos, mul_div_assoc]
    nlinarith only [hb, hp, he, Real.sq_sqrt hz.le, Real.sqrt_nonneg z]
  rw [Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  refine (Nat.floor_le (div_nonneg Real.pi_pos.le hd.1.le)).trans ?_
  rw [div_le_iff₀ hd.1, show ((r + m : ℕ) : ℝ) / r = z⁻¹ from (inv_div _ _).symm,
    Real.sqrt_inv, frequency]
  have h := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Real.pi * (Real.sqrt z)⁻¹ by positivity)
  have he : Real.pi * (Real.sqrt z)⁻¹ * (2 * Real.sqrt z) = 2 * Real.pi := by
    have hroot := Real.sqrt_pos.mpr hz
    field_simp
  linarith only [h, he]

/-- Marked mass on the output of the actual integer query circuit. -/
def read (x : Amps r m) (t : ℕ) : ℝ :=
  MeasureProb (Run (arbitraryPhaseOracle r m) (RepeatCircuit (arbitraryIteration r m) t)
    (joinSearchAmps x)) (arbitraryMarkedEvent r m)

/-- An attempt consists of exactly `t` queries and `t` diffusion macros. -/
theorem read_cost (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (t : ℕ) :
    read x t = probMarked (orbit x t) ∧
      QueryCount (RepeatCircuit (arbitraryIteration r m) t) = t ∧
      GateCount (RepeatCircuit (arbitraryIteration r m) t) = t := by
  rw [read, run_arbitrary_iterations hr hm, joined_marked_probability,
    queryCount_repeatCircuit, gateCount_repeatCircuit]
  exact ⟨rfl, Nat.mul_one _, Nat.mul_one _⟩

/-- The phase of the first readout, which the random choices never use. -/
def phase (x : Amps r m) (t : ℕ) : ℝ := frequency r m * t + (hC x).arg

/-- The source cosine at every integer offset. -/
theorem read_offset (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (t j : ℕ) :
    read x (t + j) = successAt (Pav x) (DeltaP x) (phase x t + frequency r m * j) := by
  rw [(read_cost hr hm x _).1, probMarked_eq_phase _ _ hr hm, Nat.cast_add]
  unfold phase frequency
  congr 1
  ring

/-- On a normalized input every integer readout is between zero and the
continuous envelope, and that envelope is at most one. -/
theorem read_bounds (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hx : probMarked x + probUnmarked x = 1) (t : ℕ) :
    0 ≤ read x t ∧ read x t ≤ Pmax x ∧ Pmax x ≤ 1 := by
  rw [(read_cost hr hm x t).1]
  refine ⟨Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _), ?_,
    (normalized_baseline_and_peak hr hm x hx).2⟩
  rw [probMarked_eq_phase _ _ hr hm]
  exact cos_model_le_Pmax _ _ _ (DeltaP_nonneg x)

/-- Success probability of the independent second trial, including
its classical choice of an integer stopping time. -/
def second (x : Amps r m) (t : ℕ) : ℝ :=
  mix (frequency r m) (fun j => read x (t + j))

/-- At least one marginal is at or above the mean for every start time. -/
theorem pair_average (hr : 1 ≤ r) (hrm : r ≤ m) (x : Amps r m) (t : ℕ) :
    Pav x ≤ max (read x t) (second x t) := by
  have hd := (frequency_range hr hrm).1
  have h := unknown_phase hd.1 hd.2 (Pav x) (DeltaP x) (phase x t)
  have h0 := read_offset hr (hr.trans hrm) x t 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at h0
  simp only [second, read_offset hr (hr.trans hrm), h0]
  exact h

/-- An alternative single randomized experiment hits the mean exactly.
This holds at every unknown input phase, even when the envelope vanishes. -/
theorem one_average (hr : 1 ≤ r) (hrm : r ≤ m) (x : Amps r m) (t : ℕ) :
    choose (frequency r m) (fun j => read x (t + j)) = Pav x := by
  have hd := (frequency_range hr hrm).1
  simp only [read_offset hr (hr.trans hrm)]
  exact choose_baseline hd.1 hd.2 _ _ _

end Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair
