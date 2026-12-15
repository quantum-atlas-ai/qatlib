/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.SearchBudget

/-!
# Expected cost of unbounded quantum search

The source restart schedule of [BrassardEtAl2002], Theorem 3, samples depths starting at
one. A fixed-depth trial's success is at most its amplification length times the square root
of the initial marked mass. Summing over the actual reached rounds gives a lower bound for
each of the two source ledgers, including preparation, inverse preparation and mark checks.
The costs count ideal accesses in the given model.
-/

@[expose] public section

open Matrix Filter
open scoped ENNReal Topology

namespace Qatlib.Papers.AmpEstBrass00.OffGridQPE

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Repeated sine addition bounds the amplified amplitude by the unamplified amplitude
times the number of summands. -/
private theorem abs_sin_nat_mul_le (θ : ℝ) (k : ℕ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (Real.abs_sin_add_le _ _).trans (by linarith)

/-- A depth-`d` amplification trial has success at most `(2d + 1)√a`. -/
theorem depth_success_le_amplitude (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (d : ℕ)
    (ha : 0 < MeasureProb (preparedAAState A j) S) :
    depthSuccessMass A j S d ≤ (2 * (d : ℝ) + 1) *
      Real.sqrt (MeasureProb (preparedAAState A j) S) := by
  set a := MeasureProb (preparedAAState A j) S
  have ha1 : a ≤ 1 :=
    measureProb_le_one ((prepared_aa_reflection_and_access A j S hA).2.1) S
  rcases eq_or_lt_of_le ha1 with heq | hlt
  · unfold depthSuccessMass
    rw [(prepared_aa_endpoint_states A j S d hA).2 heq, measureProb_smul, heq]
    have hfull : MeasureProb (preparedAAState A j) S = 1 := heq
    simp only [norm_pow, norm_neg, norm_one, one_pow, hfull, Real.sqrt_one, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · have hs := Real.sqrt_pos.mpr ha
    let θ := Real.arcsin (Real.sqrt a)
    have hsin : Real.sin θ = Real.sqrt a :=
      Real.sin_arcsin (by linarith) (Real.sqrt_le_one.mpr ha1)
    have hθ0 : 0 < θ := Real.arcsin_pos.mpr hs
    have hθ1 : θ < Real.pi / 2 :=
      Real.arcsin_lt_pi_div_two.mpr (by rwa [Real.sqrt_lt' zero_lt_one, one_pow])
    have hprob : a = Real.sin θ ^ 2 := by rw [hsin, Real.sq_sqrt ha.le]
    rw [depthSuccessMass_eq_sin A j S θ d hA hθ0 hθ1 hprob]
    calc
      _ = |Real.sin ((2 * (d : ℝ) + 1) * θ)| ^ 2 := (sq_abs _).symm
      _ ≤ |Real.sin ((2 * (d : ℝ) + 1) * θ)| := by
        have h := Real.abs_sin_le_one ((2 * (d : ℝ) + 1) * θ)
        nlinarith [mul_nonneg (abs_nonneg (Real.sin ((2 * (d : ℝ) + 1) * θ)))
          (sub_nonneg.mpr h)]
      _ ≤ _ := by
        simpa [hsin, abs_of_nonneg hs.le] using abs_sin_nat_mul_le θ (2 * d + 1)

/-- Success in a round is at most the direct success mass plus twice the initial amplitude times the round's
expected marking cost. The direct check and the randomized fallback retain their actual charges. -/
private theorem round_success_le_charge (A : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (l : ℕ)
    (ha : 0 < MeasureProb (preparedAAState A j) S) :
    event (sourceQSearchRound A hA j S l) (fun out => ∃ y, out.1 = some y) ≤
      ENNReal.ofReal (2 * Real.sqrt (MeasureProb (preparedAAState A j) S)) *
        expectation (sourceQSearchRound A hA j S l) ledger2 +
      ENNReal.ofReal (MeasureProb (preparedAAState A j) S) := by
  classical
  let a := MeasureProb (preparedAAState A j) S
  let c := ENNReal.ofReal (2 * Real.sqrt a)
  let M := qSearchWindow l
  let uniform := PMF.uniformOfFinset (Finset.univ : Finset (Fin M))
    ⟨⟨0, qSearchWindow_pos l⟩, Finset.mem_univ _⟩
  let trial (i : Fin M) := preparedAATrial A hA j S
    (⟨sourceDepth M i, Nat.lt_succ_self _⟩ : Fin (sourceDepth M i + 1))
  let fallback (i : Fin M) := PMF.bind (trial i) fun st => PMF.pure
    (if st.1.1 ∈ S then some st.1.1 else none, 2 + 2 * sourceDepth M i, 2 + sourceDepth M i)
  let direct := preparedAATrial A hA j S (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  let branch (st : (I × ℕ) × ℕ) :=
    if st.1.1 ∈ S then PMF.pure (some st.1.1, 1, 1) else PMF.bind uniform fallback
  change event (PMF.bind direct branch) _ ≤ c * expectation (PMF.bind direct branch) ledger2 + ENNReal.ofReal a
  have hexp (p : PMF (Option I × ℕ × ℕ)) :
      c * expectation p ledger2 = expectation p (fun out => c * ledger2 out) :=
    (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul _ _ _).symm
  have hevent {α : Type} (p : PMF α) (f : α → PMF (Option I × ℕ × ℕ)) :
      event (PMF.bind p f) (fun out => ∃ y, out.1 = some y) =
        expectation p (fun x => event (f x) (fun out => ∃ y, out.1 = some y)) := by
    rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq, expectation_bind]
    rfl
  have hfall (i : Fin M) :
      event (fallback i) (fun out => ∃ y, out.1 = some y) ≤
        c * expectation (fallback i) ledger2 := by
    have he :
        event (fallback i) (fun out => ∃ y, out.1 = some y) =
          event (trial i) (fun st => st.1.1 ∈ S) := by
      dsimp only [fallback]
      rw [hevent, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq
        (trial i)]
      apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
      intro st
      rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq, expectation_pure]
      by_cases h : st.1.1 ∈ S <;> simp [h]
    have hc : expectation (fallback i) ledger2 = (2 + sourceDepth M i : ℕ) := by
      dsimp only [fallback]
      rw [expectation_bind]
      simp only [expectation_pure, ledger2, expectation_const]
    rw [he, hc]
    change event (preparedAATrial A hA j S
      (⟨sourceDepth M i, _⟩ : Fin (sourceDepth M i + 1))) _ ≤ _
    rw [(prepared_aa_trial_actual_metadata A j S hA _).2.2]
    change ENNReal.ofReal (depthSuccessMass A j S (sourceDepth M i)) ≤
      ENNReal.ofReal (2 * Real.sqrt a) * (↑(2 + sourceDepth M i : ℕ) : ℝ≥0∞)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.sqrt a)]
    apply ENNReal.ofReal_le_ofReal
    have hb := depth_success_le_amplitude A hA j S (sourceDepth M i) ha
    push_cast
    dsimp [a] at *
    nlinarith [Real.sqrt_nonneg (MeasureProb (preparedAAState A j) S)]
  rw [hevent, hexp, expectation_bind]
  have hsplit (st : (I × ℕ) × ℕ) :
      event (branch st) (fun out => ∃ y, out.1 = some y) ≤
        expectation (branch st) (fun out => c * ledger2 out) +
          (if st.1.1 ∈ S then 1 else 0) := by
    by_cases h : st.1.1 ∈ S
    · simp only [branch, h, ite_true, expectation_pure, ledger2, Nat.cast_one, mul_one]
      exact (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _).trans
        (le_add_of_nonneg_left bot_le)
    · simp only [branch, h, ite_false, add_zero]
      rw [hevent, expectation_bind]
      exact Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
        (fun i => (hfall i).trans (hexp _).le)
  refine (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
    hsplit).trans_eq ?_
  rw [expectation_add]
  congr 1
  trans event direct (fun st => st.1.1 ∈ S)
  · rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq]
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
    intro st
    by_cases h : st.1.1 ∈ S <;> simp [h]
  · exact directABranch_mass A hA j S


/-- The marking counter is at least one in every round, including direct success. -/
private theorem round_mark_expectation_ge_one (A : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (l : ℕ) :
    1 ≤ expectation (sourceQSearchRound A hA j S l) ledger2 := by
  rw [sourceQSearchRound, windowRound, expectation_bind, ← expectation_const _ 1]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro st
  split_ifs
  · simp [expectation_pure, ledger2]
  · rw [expectation_bind, ← expectation_const _ 1]
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
    intro i
    rw [expectation_bind]
    simp only [expectation_pure, ledger2, expectation_const]
    exact_mod_cast (show 1 ≤ 2 + sourceDepth (qSearchWindow l) i by omega)

/-- Reaching one more round multiplies the reach mass by the last round's failure mass. -/
private theorem reach_snoc (fail : ℕ → ℝ≥0∞) (r k : ℕ) :
    reachMass fail r (k + 1) = reachMass fail r k * fail (r + k) := by
  induction k generalizing r with
  | zero => simp [reachMass_zero, reachMass_succ]
  | succ k ih =>
    rw [reachMass_succ, ih (r + 1), reachMass_succ, mul_assoc]
    rw [show r + 1 + k = r + (k + 1) by omega]

/-- The normalized stopping-index mass is the reach mass times the success mass of that round. -/
private theorem stop_mass_eq_reach_mul_success (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (k : ℕ) :
    sourceStopMass A hA j S k = sourceReachMass A hA j S k *
      event (sourceQSearchRound A hA j S (k + 1)) (fun out => ∃ y, out.1 = some y) := by
  have hcomp := event_compl (sourceQSearchRound A hA j S (k + 1))
    (fun out => ∃ y, out.1 = some y)
  have hnone : ∀ out : Option I × ℕ × ℕ, (¬ ∃ y, out.1 = some y) ↔ out.1 = none := by
    intro out
    cases h : out.1 <;> simp
  rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_congr hnone] at hcomp
  have hs : sourceReachMass A hA j S (k + 1) =
      sourceReachMass A hA j S k * sourceFailMass A hA j S (k + 1) := by
    simpa [sourceReachMass, sourceReachFrom, Nat.add_comm 1 k] using
      reach_snoc (sourceFailMass A hA j S) 1 k
  rw [sourceStopMass, sourceSurvival_eq_reachMass, sourceSurvival_eq_reachMass, hs]
  have hreach : sourceReachMass A hA j S k ≤ 1 := by
    rw [← sourceSurvival_eq_reachMass]
    exact finiteSurvival_le_one _ _ _
  have hfail : sourceFailMass A hA j S (k + 1) ≤ 1 :=
    Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _
  symm
  apply ENNReal.eq_sub_of_add_eq (((mul_le_mul' hreach hfail).trans_eq (mul_one 1)).trans_lt
    ENNReal.one_lt_top).ne
  rw [← mul_add]
  change _ * (_ + event (sourceQSearchRound A hA j S (k + 1))
    (fun out => out.1 = none)) = _
  rw [hcomp, mul_one]

/-- The stopping expectation for verified marking calls is at least `1/(3√a)`.
The bound uses each source round's success weighted by its actual reach probability. -/
theorem source_mark_cost_lower (A : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (ha : 0 < MeasureProb (preparedAAState A j) S) :
    ENNReal.ofReal (1 / (3 * Real.sqrt (MeasureProb (preparedAAState A j) S))) ≤
      sourceStopLedgerExpectation A hA j S ledger2 := by
  let a := MeasureProb (preparedAAState A j) S
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr
    (measureProb_le_one ((prepared_aa_reflection_and_access A j S hA).2.1) S)
  have ha_le : ENNReal.ofReal a ≤ ENNReal.ofReal (Real.sqrt a) := by
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.sq_sqrt ha.le, mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hround (k : ℕ) :
      event (sourceQSearchRound A hA j S k) (fun out => ∃ y, out.1 = some y) ≤
        ENNReal.ofReal (3 * Real.sqrt a) *
          expectation (sourceQSearchRound A hA j S k) ledger2 := by
    refine (round_success_le_charge A hA j S k ha).trans ?_
    have hl := round_mark_expectation_ge_one A hA j S k
    calc
      _ ≤ ENNReal.ofReal (2 * Real.sqrt a) *
            expectation (sourceQSearchRound A hA j S k) ledger2 +
          ENNReal.ofReal (Real.sqrt a) *
            expectation (sourceQSearchRound A hA j S k) ledger2 := by
        have hm := mul_le_mul' ha_le hl
        rw [mul_one] at hm
        exact add_le_add_right hm _
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hs.le]
        congr 2
        ring
  have htotal : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 * Real.sqrt a) *
      sourceStopLedgerExpectation A hA j S ledger2 := by
    calc
      1 = ∑' k, sourceStopMass A hA j S k := (PMF.tsum_coe (sourceStopLaw A hA j S ha)).symm
      _ ≤ ∑' k, ENNReal.ofReal (3 * Real.sqrt a) *
            (sourceReachMass A hA j S k *
              expectation (sourceQSearchRound A hA j S (k + 1)) ledger2) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [stop_mass_eq_reach_mul_success, mul_left_comm (ENNReal.ofReal _)]
        exact mul_le_mul' le_rfl (hround (k + 1))
      _ = _ := by rw [sourceStopLedgerExpectation, ENNReal.tsum_mul_left]
  let c := ENNReal.ofReal (3 * Real.sqrt a)
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hmul := mul_le_mul' (a := c⁻¹) (b := c⁻¹) le_rfl htotal
  rw [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] at hmul
  change ENNReal.ofReal (1 / (3 * Real.sqrt a)) ≤ _
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity : 0 < 3 * Real.sqrt a)]
  exact hmul

/-- The preparation counter dominates the marking counter on every source round. -/
private theorem round_mark_expectation_le_prepare (A : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (l : ℕ) :
    expectation (sourceQSearchRound A hA j S l) ledger2 ≤
      expectation (sourceQSearchRound A hA j S l) ledger1 := by
  rw [sourceQSearchRound, windowRound, expectation_bind, expectation_bind]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro st
  split_ifs
  · simp [expectation_pure, ledger1, ledger2]
  · rw [expectation_bind, expectation_bind]
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
    intro i
    rw [expectation_bind, expectation_bind]
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
    intro out
    simp only [expectation_pure, ledger1, ledger2, Nat.cast_le]
    omega

/-- For positive marked mass, the source search stops with probability one. Its two expected
call counts lie between `1/(3√a)` and `400/√a`, and every supported returned label is marked.
[BrassardEtAl2002], Theorem 3. -/
theorem source_search_stops_with_cost (A : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (ha : 0 < MeasureProb (preparedAAState A j) S) :
    let root := Real.sqrt (MeasureProb (preparedAAState A j) S)
    let prepare := sourceStopLedgerExpectation A hA j S ledger1
    let mark := sourceStopLedgerExpectation A hA j S ledger2
    Tendsto (sourceSurvival A hA j S) atTop (𝓝 0) ∧
      ENNReal.ofReal (1 / (3 * root)) ≤ mark ∧ mark ≤ prepare ∧
      prepare ≤ ENNReal.ofReal (400 / root) ∧
      ∀ fuel out, out ∈ (sourceQSearchLoop A hA j S fuel 0).support →
        ∀ y, out.1 = some y → y ∈ S := by
  refine ⟨sourceSurvival_tendsto_zero A hA j S ha, source_mark_cost_lower A hA j S ha, ?_,
    (sourceStopLedgerExpectation_le A hA j S ha).1, ?_⟩
  · apply ENNReal.tsum_le_tsum
    intro k
    exact mul_le_mul' le_rfl (round_mark_expectation_le_prepare A hA j S (k + 1))
  · intro fuel out hout
    exact sourceLoop_shape A hA j S fuel 0 out hout

end Qatlib.Papers.AmpEstBrass00.OffGridQPE
