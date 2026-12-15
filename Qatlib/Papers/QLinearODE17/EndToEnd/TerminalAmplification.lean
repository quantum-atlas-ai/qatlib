/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
public import Qatlib.Papers.QLinearODE17.Structure.Theorem9Readout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Amplifying the terminal readout of the Taylor ODE solver

[BerryEtAl2017ODE], Theorem 9, Eq. (127), gives a single-run lower bound of
`1 / (121 * g^2)` for the terminal-label measurement. We give a bounded randomized
amplification schedule that uses only the lower bound, and count the calls to the coherent
preparation and its adjoint. The input is a unitary preparation of the approximate Taylor
solution, with any additional success flags included in the marked set as needed.

## References

* [Berry et al., 2017][BerryEtAl2017ODE]
* [Brassard et al., 2002][BrassardEtAl2002]
-/

namespace Qatlib.Papers.QLinearODE17

open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath

/-- The number of uniform choices of iteration count, given the ODE growth bound. -/
noncomputable def terminalTrialCount (g : ℝ) : ℕ := ⌈11 * g⌉₊

/-- The success of a fair mixture of a direct trial and a uniformly randomized amplification
trial. The latter draws an iteration count in `{0, …, trials - 1}`. -/
noncomputable def terminalReadoutSuccess {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (seed : I) (marked : Finset I) (trials : ℕ) : ℝ :=
  let success := fun k =>
    MeasureProb
      (ApplyGate (evaluatePrepared (preparedMark marked) A (preparedAAWord seed k)) (Ket seed))
      marked
  (success 0 + (∑ k ∈ Finset.range trials, success k) / trials) / 2

/-- The double-angle identity telescopes the sum of odd-angle Born probabilities. -/
private theorem terminal_sine_sum (θ : ℝ) (n : ℕ) :
    4 * Real.sin (2 * θ) * (∑ j ∈ Finset.range n, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2) =
      2 * n * Real.sin (2 * θ) - Real.sin (4 * n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    let a : ℝ := (2 * (n : ℝ) + 1) * θ
    have hn : 4 * (n : ℝ) * θ = 2 * a - 2 * θ := by dsimp [a]; ring
    have hs : 4 * ((n : ℝ) + 1) * θ = 2 * a + 2 * θ := by dsimp [a]; ring
    change _ + 4 * Real.sin (2 * θ) * Real.sin a ^ 2 = _
    have hcos : Real.cos (2 * a) = 1 - 2 * Real.sin a ^ 2 := by
      rw [Real.cos_two_mul' a]
      linarith [Real.sin_sq_add_cos_sq a]
    rw [hn, hs, Real.sin_add, Real.sin_sub, hcos]
    ring

/-- For a small initial angle, the uniform trial succeeds with probability at least one
quarter whenever the trial count times the initial amplitude is at least one. -/
private theorem terminal_uniform_success {θ : ℝ} {n : ℕ} (hθ : 0 < θ)
    (hquarter : θ ≤ Real.pi / 4) (hn : 1 ≤ (n : ℝ) * Real.sin θ) :
    1 / 4 ≤ (∑ j ∈ Finset.range n, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2) / n := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hn' : 0 < (n : ℝ) := by
    by_contra! h
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1))
      (hn.trans (mul_nonpos_of_nonpos_of_nonneg h hs.le))
  have hc : (1 : ℝ) ≤ 2 * Real.cos θ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos]) hquarter
    rw [Real.cos_pi_div_four] at h
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hdouble : Real.sin θ ≤ Real.sin (2 * θ) := by
    rw [Real.sin_two_mul]
    nlinarith [mul_le_mul_of_nonneg_left hc hs.le]
  have hsin : 0 < Real.sin (2 * θ) := hs.trans_le hdouble
  have hbudget : 1 ≤ (n : ℝ) * Real.sin (2 * θ) :=
    hn.trans (mul_le_mul_of_nonneg_left hdouble hn'.le)
  have hupper := Real.sin_le_one (4 * (n : ℝ) * θ)
  have hsum := terminal_sine_sum θ n
  apply (le_div_iff₀ hn').2
  apply (le_of_mul_le_mul_left ?_ hsin)
  linarith only [hsum, hbudget, hupper]

/-- With the terminal probability lower bound in [BerryEtAl2017ODE], Eq. (127), a fair
choice between no amplification and a uniform trial among `⌈11g⌉` iteration counts gives
success probability at least `1/8`. The schedule is independent of the initial angle. -/
theorem terminal_readout_success_ge {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (seed : I) (marked : Finset I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) {g : ℝ} (hg : 1 ≤ g)
    (hmin : 1 / (121 * g ^ 2) ≤ MeasureProb (preparedAAState A seed) marked) :
    1 / 8 ≤ terminalReadoutSuccess A seed marked (terminalTrialCount g) := by
  let p := MeasureProb (preparedAAState A seed) marked
  let n := terminalTrialCount g
  have hg' : 0 < g := by linarith
  have hn : 11 * g ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : 0 < (n : ℝ) := by linarith
  have hp : 0 < p := (by positivity : 0 < 1 / (121 * g ^ 2)).trans_le hmin
  have hmax : p ≤ 1 := measureProb_le_one (normalized_applyGate hA (normalized_ket seed)) marked
  let success := fun k =>
    MeasureProb
      (ApplyGate (evaluatePrepared (preparedMark marked) A (preparedAAWord seed k)) (Ket seed))
      marked
  have hzero : success 0 = p := by
    simp [success, p, preparedAAWord, evaluatePrepared, preparedInstruction, preparedAAState]
  have hnonneg : 0 ≤ (∑ k ∈ Finset.range n, success k) / n := by
    apply div_nonneg _ hn'.le
    apply Finset.sum_nonneg
    intro k _
    exact measureProb_nonneg _ _
  change 1 / 8 ≤ (success 0 + (∑ k ∈ Finset.range n, success k) / n) / 2
  rw [hzero]
  by_cases hdirect : 1 / 4 ≤ p
  · linarith
  have hsqle : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hmax
  let θ := Real.arcsin (Real.sqrt p)
  have hθpos : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hp)
  have hsin : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hsqle
  have hsin2 : Real.sin θ ^ 2 = p := by rw [hsin, Real.sq_sqrt hp.le]
  have hθle : θ ≤ Real.pi / 4 := by
    have hsinQuarter : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsinQuarterPos : 0 ≤ Real.sin (Real.pi / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    by_contra! h
    have h' := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi / 4) (y := θ) (by linarith [Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) h.le
    have := pow_le_pow_left₀ hsinQuarterPos h' 2
    linarith
  have hθhalf : θ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hbound : 1 / (11 * g) ≤ Real.sin θ := by
    have hsq : (1 / (11 * g)) ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [hsin2]
      convert hmin using 1
      ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by rw [hsin]; positivity) hsq
  have hprod : 1 ≤ (n : ℝ) * Real.sin θ := by
    have hinv : 1 ≤ (n : ℝ) * (1 / (11 * g)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact hn
    exact hinv.trans (mul_le_mul_of_nonneg_left hbound hn'.le)
  have heq : ∀ k, success k = Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
    intro k
    rw [show success k = _ from
      congrArg (fun ψ => MeasureProb ψ marked)
        (prepared_aa_separate_access_word A seed marked k hA).2.2.2.2.2]
    exact prepared_aa_born_success A seed marked θ k hA hθpos hθhalf hsin2.symm
  have h := terminal_uniform_success hθpos hθle hprod
  simp only [heq]
  linarith

/-- Amplification multiplies all marked coordinates by the same scalar. Whenever a branch
can be accepted, the conditional state on the marked subspace is unchanged up to phase. -/
theorem terminal_readout_marked_coordinates {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (seed : I) (marked : Finset I) (k : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hp : 0 < MeasureProb (preparedAAState A seed) marked) :
    ∃ c : ℂ, ∀ i ∈ marked,
      ApplyGate (evaluatePrepared (preparedMark marked) A (preparedAAWord seed k)) (Ket seed) i =
        c * preparedAAState A seed i := by
  let p := MeasureProb (preparedAAState A seed) marked
  have hmax : p ≤ 1 := measureProb_le_one (normalized_applyGate hA (normalized_ket seed)) marked
  rw [(prepared_aa_separate_access_word A seed marked k hA).2.2.2.2.2]
  rcases hmax.lt_or_eq with hlt | heq
  · let θ := Real.arcsin (Real.sqrt p)
    have hθpos : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hp)
    have hsqrt : Real.sqrt p < 1 := by simpa using Real.sqrt_lt_sqrt hp.le hlt
    have hsin : Real.sin θ = Real.sqrt p :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hsqrt.le
    have hθhalf : θ < Real.pi / 2 := by
      refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) ?_
      intro heq
      rw [heq, Real.sin_pi_div_two] at hsin
      exact hsqrt.ne hsin.symm
    have hsin2 : Real.sin θ ^ 2 = p := by rw [hsin, Real.sq_sqrt hp.le]
    rw [prepared_aa_actual_rotation A seed marked θ k hA hθpos hθhalf hsin2.symm]
    refine ⟨(Real.sin ((2 * (k : ℝ) + 1) * θ) / Real.sin θ : ℝ), fun i hi => ?_⟩
    simp [collapse_apply, hi]
  · rw [(prepared_aa_endpoint_states A seed marked k hA).2 heq]
    exact ⟨(-1 : ℂ) ^ k, fun _ _ => rfl⟩

/-- Every branch of the randomized schedule uses exactly `2k+1` invocations of the coherent
preparation or its adjoint and `k` marking reflections. The preparation count is at most
`22g+1`, including the initial preparation. -/
theorem terminal_readout_access {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (seed : I) (marked : Finset I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) {g : ℝ} (hg : 1 ≤ g)
    {k : ℕ} (hk : k < terminalTrialCount g) :
    PreparedCircuitValid (preparedAAWord seed k) ∧
    preparedDataQueries (preparedAAWord seed k) = k ∧
    preparedInputQueries (preparedAAWord seed k) = 2 * k + 1 ∧
    preparedFixedGates (preparedAAWord seed k) = k ∧
    (preparedInputQueries (preparedAAWord seed k) : ℝ) ≤ 22 * g + 1 := by
  obtain ⟨hv, hd, hi, hf, _⟩ := prepared_aa_separate_access_word A seed marked k hA
  refine ⟨hv, hd, hi, hf, ?_⟩
  have hkn : (k : ℝ) + 1 ≤ (terminalTrialCount g : ℝ) := by exact_mod_cast hk
  have hn : (terminalTrialCount g : ℝ) < 11 * g + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  rw [hi, Nat.cast_add, Nat.cast_mul]
  norm_num
  linarith

open Qatlib.Papers.QLinearODE17.TaylorAnalysis
open Qatlib.Papers.QLinearODE17.StructureCore
open Qatlib.Concepts.BlockEncoding.Postselection

/-- For `p = m`, the block lower bound of [BerryEtAl2017ODE], Theorem 7, and a full-state
preparation error bounded by the Section 7 tolerance at `ε ≤ 1/2) give the single-run
success in Eq. (127) and the amplified constant success guarantee. -/
theorem taylor_terminal_readout_success_ge {N : Type} [Fintype N] [DecidableEq N]
    {m : ℕ} (hm : 0 < m) (k : ℕ) {g : ℝ} (hg : 1 ≤ g)
    (A : Matrix (Fin (m * (k + 1) + m + 1) × N) (Fin (m * (k + 1) + m + 1) × N) ℂ)
    (seed : Fin (m * (k + 1) + m + 1) × N)
    (hA : A ∈ Matrix.unitaryGroup (Fin (m * (k + 1) + m + 1) × N) ℂ)
    (ideal : QState (Fin (m * (k + 1) + m + 1) × N))
    (happrox : ‖stateVector (preparedAAState A seed) - stateVector ideal‖ ≤
      1 / (50 * Real.sqrt m * g))
    (hideal : ∀ j : Fin (m + 1),
      1 / Real.sqrt ((m : ℝ) + 77 * m * g ^ 2) ≤
        ‖stateVector (taylorBlock ideal (taylorFinalLabel m k m j.val
          (Nat.le_of_lt_succ j.isLt)))‖) :
    let marked := (taylorSuccessSet m k m : Finset (Fin (m * (k + 1) + m + 1) × N))
    1 / (121 * g ^ 2) ≤ MeasureProb (preparedAAState A seed) marked ∧
      1 / 8 ≤ terminalReadoutSuccess A seed marked (terminalTrialCount g) := by
  let ψ := preparedAAState A seed
  let marked := (taylorSuccessSet m k m : Finset (Fin (m * (k + 1) + m + 1) × N))
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hg' : 0 < g := by linarith
  have hroot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hM
  have hden : 0 < Real.sqrt ((m : ℝ) + 77 * m * g ^ 2) := by positivity
  have hD : Real.sqrt ((m : ℝ) + 77 * m * g ^ 2) ≤ 9 * Real.sqrt m * g := by
    apply (Real.sqrt_le_left (by positivity)).2
    calc
      (m : ℝ) + 77 * m * g ^ 2 ≤ 81 * m * g ^ 2 := by
        have hmulg := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ g ^ 2 by nlinarith) hM.le
        nlinarith
      _ = (9 * Real.sqrt m * g) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM.le]
        ring
  have hblock (j : Fin (m + 1)) :
      (1 / (11 * Real.sqrt m * g)) ^ 2 ≤
        ‖stateVector (taylorBlock ψ
          (taylorFinalLabel m k m j.val (Nat.le_of_lt_succ j.isLt)))‖ ^ 2 := by
    let label := taylorFinalLabel m k m j.val (Nat.le_of_lt_succ j.isLt)
    have herror := (taylor_block_error_le ψ ideal label).trans happrox
    have htriangle := norm_sub_norm_le
      (stateVector (taylorBlock ideal label)) (stateVector (taylorBlock ψ label))
    rw [norm_sub_rev] at htriangle
    have hpert := htriangle.trans herror
    have hbase := (one_div_le_one_div_of_le hden hD).trans (hideal j)
    have hr : 1 / (11 * Real.sqrt m * g) + 1 / (50 * Real.sqrt m * g) ≤
        1 / (9 * Real.sqrt m * g) := by
      field_simp
      norm_num
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  have hsingle : 1 / (121 * g ^ 2) ≤ MeasureProb ψ marked := by
    change _ ≤ MeasureProb ψ (taylorSuccessSet m k m)
    rw [taylor_success_mass_blocks]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hblock j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    apply le_trans _ hsum
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hM.le]
    rw [Nat.cast_add, Nat.cast_one, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_nonneg g]
  exact ⟨hsingle, terminal_readout_success_ge A seed marked hA hg hsingle⟩

end Qatlib.Papers.QLinearODE17
