/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Rounded paired measurement for generalized Grover search

Section IV.B of [BihamEtAl2001] uses two fresh runs whose measurement times
are half a probability period apart. Rounding that separation gives actual
integer-length query words. The resulting success probability for an
independent pair is bounded uniformly over the unknown initial phase.
The bound uses the source's cosine profile for the discrete orbit.

[Fixed source, p. 7](https://arxiv.org/pdf/quant-ph/0010077v1#page=7).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.RecurGrover00.MainResults

namespace Qatlib.Papers.RecurGrover00.MainResults

variable {M U : Type} [Fintype M] [Fintype U] [DecidableEq M] [DecidableEq U]

/-- The marked rotation used as the query in the generalized Grover word. -/
def generalizedPhaseQuery (γ : ℝ) : Matrix (StateIndex M U) (StateIndex M U) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => Complex.exp (Complex.I * (γ : ℂ))) (fun _ => 1))

/-- The diffusion macro around the chosen reference vector. -/
def generalizedDiffusion (β : ℝ) (η : QState (StateIndex M U)) :
    Matrix (StateIndex M U) (StateIndex M U) ℂ :=
  Matrix.of fun x y =>
    ((1 - Complex.exp (Complex.I * (β : ℂ))) * η x) * star (η y) - if x = y then 1 else 0

/-- One generalized iteration, with the two rotations taken as supplied macros. -/
def generalizedIteration (β : ℝ) (η : QState (StateIndex M U)) : Circuit (StateIndex M U) :=
  [Step.query, Step.gate (generalizedDiffusion β η)]

/-- The actual query-and-diffusion iteration implements the paper's recurrence. -/
theorem run_generalized_iteration (β γ : ℝ) (η a : QState (StateIndex M U)) :
    Run (generalizedPhaseQuery γ) (generalizedIteration β η) a = groverStep β γ η a := by
  simp only [generalizedIteration, run_query, run_gate, run_nil, generalizedPhaseQuery,
    applyGate_diagonal]
  have hrot : (fun i => Sum.elim (fun _ : M => Complex.exp (Complex.I * (γ : ℂ)))
      (fun _ : U => 1) i * a i) = phaseMarked γ a := by
    funext i
    cases i <;> simp [phaseMarked]
  rw [hrot]
  funext x
  unfold groverStep ApplyGate generalizedDiffusion GApply
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The recurrence can be iterated by a concrete query word. -/
theorem run_generalized_iterations (β γ : ℝ) (η a : QState (StateIndex M U)) (k : ℕ) :
    Run (generalizedPhaseQuery γ) (RepeatCircuit (generalizedIteration β η) k) a =
      (groverStep β γ η)^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [RepeatCircuit, run_append, run_generalized_iteration, ih, Function.iterate_succ_apply]

/-- The measurement event containing all marked labels. -/
def generalizedMarkedEvent (M U : Type) [Fintype M] : Finset (StateIndex M U) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The measured marked probability after the specified number of iterations. -/
def generalizedSuccess (β γ : ℝ) (η a : QState (StateIndex M U)) (k : ℕ) : ℝ :=
  MeasureProb (Run (generalizedPhaseQuery γ) (RepeatCircuit (generalizedIteration β η) k) a)
    (generalizedMarkedEvent M U)

/-- Round the half-period separation to a natural number of iterations. -/
def roundedHalfPeriod (ω : ℝ) : ℕ := ⌊Real.pi / (2 * ω) + 1 / 2⌋₊

private theorem rounded_half_period_phase_error {ω : ℝ} (hω : 0 < ω) :
    |2 * ω * (roundedHalfPeriod ω : ℝ) - Real.pi| ≤ ω := by
  let T := Real.pi / (2 * ω)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hup := Nat.floor_le (show 0 ≤ T + 1 / 2 by linarith)
  have hlo := Nat.lt_floor_add_one (T + 1 / 2)
  have hb : |(roundedHalfPeriod ω : ℝ) - T| ≤ 1 / 2 := by
    change |(⌊T + 1 / 2⌋₊ : ℝ) - T| ≤ 1 / 2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmul : 2 * ω * T = Real.pi := by
    dsimp [T]
    field_simp
  rw [show 2 * ω * (roundedHalfPeriod ω : ℝ) - Real.pi =
    (2 * ω) * ((roundedHalfPeriod ω : ℝ) - T) by linarith]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ω)]
  nlinarith [mul_le_mul_of_nonneg_left hb hω.le]

/-- Every initial phase admits a two-run guarantee after rounding the source separation. -/
theorem rounded_pair_cosine_bound {Pav Δ ω φ : ℝ} (hω : 0 < ω) (hωπ : ω ≤ Real.pi)
    (hΔ : 0 ≤ Δ) :
    2 * (Pav - Δ * Real.sin (ω / 2)) ≤
      (Pav - Δ * Real.cos (2 * φ)) +
        (Pav - Δ * Real.cos (2 * (ω * (roundedHalfPeriod ω : ℝ) + φ))) := by
  let e := 2 * ω * (roundedHalfPeriod ω : ℝ) - Real.pi
  have he : |e| ≤ ω := rounded_half_period_phase_error hω
  have harg : |e / 2| ≤ ω / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hs : |Real.sin (e / 2)| ≤ Real.sin (ω / 2) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (e / 2), Real.pi_pos])
      (by linarith) harg
  have hd : Real.cos (2 * φ) - Real.cos (2 * φ + e) ≤ 2 * Real.sin (ω / 2) := by
    calc
      _ ≤ |Real.cos (2 * φ) - Real.cos (2 * φ + e)| := le_abs_self _
      _ = 2 * (|Real.sin ((2 * φ + (2 * φ + e)) / 2)| * |Real.sin (e / 2)|) := by
        rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [show (2 * φ - (2 * φ + e)) / 2 = -(e / 2) by ring, Real.sin_neg, abs_neg]
        ring
      _ ≤ _ := by
        have hsin := mul_le_mul_of_nonneg_right
          (Real.abs_sin_le_one ((2 * φ + (2 * φ + e)) / 2)) (abs_nonneg (Real.sin (e / 2)))
        linarith
  rw [show 2 * (ω * (roundedHalfPeriod ω : ℝ) + φ) =
    (2 * φ + e) + Real.pi by dsimp [e]; ring, Real.cos_add_pi]
  nlinarith [mul_le_mul_of_nonneg_left hd hΔ]

/-- Two independent fresh runs, one at time zero and one after the rounded half-period,
have the stated marked-output probability and exact worst-case query and macro counts. -/
theorem rounded_generalized_readout (β γ : ℝ) (η a : QState (StateIndex M U))
    {Pav Δ ω φ : ℝ} (hω : 0 < ω) (hωπ : ω ≤ Real.pi) (hΔ : 0 ≤ Δ)
    (hbase : Δ ≤ Pav) (htop : Pav + Δ ≤ 1)
    (hprofile : ∀ t : ℕ, generalizedSuccess β γ η a t =
      Pav - Δ * Real.cos (2 * (ω * (t : ℝ) + φ))) :
    let k := roundedHalfPeriod ω
    let p₀ := generalizedSuccess β γ η a 0
    let p₁ := generalizedSuccess β γ η a k
    Pav - Δ * Real.sin (ω / 2) ≤ 1 - (1 - p₀) * (1 - p₁) ∧
    QueryCount (RepeatCircuit (generalizedIteration β η) k) = k ∧
    GateCount (RepeatCircuit (generalizedIteration β η) k) = k := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hprofile, hprofile]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have hsum := rounded_pair_cosine_bound (Pav := Pav) (φ := φ) hω hωπ hΔ
    have hb (θ : ℝ) : 0 ≤ Pav - Δ * Real.cos θ ∧ Pav - Δ * Real.cos θ ≤ 1 := by
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hΔ],
        by nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hΔ]⟩
    have hp := hb (2 * φ)
    have hq := hb (2 * (ω * (roundedHalfPeriod ω : ℝ) + φ))
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2), mul_nonneg hq.1 (sub_nonneg.mpr hp.2)]
  · rw [queryCount_repeatCircuit]
    exact Nat.mul_one _
  · rw [gateCount_repeatCircuit]
    exact Nat.mul_one _

end Qatlib.Papers.RecurGrover00.MainResults
