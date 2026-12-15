/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# Lower bounds for adaptive record responses

The access model assigns a unitary on a finite workspace to each hidden input.
Protocols are finite observed circuits with unitary gates, projective measurements,
measurement feedback and branch-dependent stopping. Each oracle call counts once.
A bounded vector payoff is decoded from the terminal record, and the response is its
Born expectation, with no conditioning on a selected outcome.

We use the Euclidean operator norm for queries, the trace norm for mixed-state
preparation, and the real inner-product norm for the response (in particular the
Euclidean norm for finite vectors). Scalarization along the difference of the
responses transfers the record hybrid bound with no dimension factor.
Accuracy refers to the expected payoff, so it does not impose a success probability
for a single decoded record. The access model does not include inverse queries
or arbitrary instruments as additional primitives.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.ResponseBound.AdaptiveBound

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- Forward access to a hidden input through a unitary on a fixed finite workspace,
including any work registers used by the protocol. -/
abbrev UnitaryAccess (X : Type*) (d : ℕ) := X → Matrix.unitaryGroup (Fin d) ℂ

/-- The Born expectation of the decoded vector on the complete terminal record. -/
noncomputable def recordResponse (U : Matrix (Fin d) (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (payoff : List (ℕ × ℕ) → E) : E :=
  ((observedMixedTraces U P ρ).map fun t => mixedMass t • payoff t.outcomes).sum

/-- Centered scalarization of a bounded payoff is a statistic in the unit interval. -/
private theorem scalar_statistic_mem (payoff : List (ℕ × ℕ) → E)
    {R : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R) (e : E) (he : ‖e‖ = 1)
    (h : List (ℕ × ℕ)) : 0 ≤ (⟪e, payoff h⟫_ℝ + R) / (2 * R) ∧
      (⟪e, payoff h⟫_ℝ + R) / (2 * R) ≤ 1 := by
  have hb := abs_real_inner_le_norm e (payoff h)
  rw [he, one_mul] at hb
  obtain ⟨hl, hu⟩ := abs_le.mp (hb.trans (hp h))
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_iff₀ (by positivity)).2 (by linarith)⟩

/-- Summing the affine scalarization contributes one constant weighted by total trace mass. -/
private theorem sum_scalar_statistic (l : List (MixedBranchTrace d))
    (payoff : List (ℕ × ℕ) → E) (e : E) (R : ℝ) (hR : R ≠ 0) :
    2 * R * (l.map fun t => mixedMass t * ((⟪e, payoff t.outcomes⟫_ℝ + R) / (2 * R))).sum =
      ⟪e, (l.map fun t => mixedMass t • payoff t.outcomes).sum⟫_ℝ +
        R * (l.map mixedMass).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, inner_add_right, real_inner_smul_right]
    rw [mul_add, ih]
    field_simp
    ring

/-- At trace one, the centered scalar expectation recovers the projected vector response. -/
private theorem scalar_statistic_eq (U : Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) (e : E) (R : ℝ) (hR : R ≠ 0) :
    2 * R * observedRecordExpectation U P ρ (fun h => (⟪e, payoff h⟫_ℝ + R) / (2 * R)) =
      ⟪e, recordResponse U P ρ payoff⟫_ℝ + R := by
  unfold observedRecordExpectation recordResponse
  rw [sum_scalar_statistic _ payoff e R hR, observedMixedTraces_mass_sum U U.property P hP,
    hρ, mul_one]

/-- A uniform bound on unit-vector projections gives an inner-product norm bound. -/
private theorem norm_le_of_unit_projections {v : E} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ e : E, ‖e‖ = 1 → |⟪e, v⟫_ℝ| ≤ b) : ‖v‖ ≤ b := by
  by_cases hv : v = 0
  · simpa [hv] using hb
  have hvn := norm_pos_iff.mpr hv
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  have hproj : ⟪‖v‖⁻¹ • v, v⟫_ℝ = ‖v‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hvn.ne', one_mul]
  simpa [hproj, abs_of_nonneg (norm_nonneg v)] using h _ hunit

/-- A uniform scalar hybrid estimate lifts to the full vector response with factor twice
the payoff radius. Both runs use the same circuit and decoder. -/
private theorem response_sub_le (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ τ : Matrix (Fin d) (Fin d) ℂ) (hρ : (trace ρ).re = 1) (hτ : (trace τ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    (hp : ∀ h, ‖payoff h‖ ≤ R)
    (h : ∀ f : List (ℕ × ℕ) → ℝ, (∀ r, 0 ≤ f r ∧ f r ≤ 1) →
      |observedRecordExpectation U P ρ f - observedRecordExpectation V P τ f| ≤ b) :
    ‖recordResponse U P ρ payoff - recordResponse V P τ payoff‖ ≤ 2 * R * b := by
  apply norm_le_of_unit_projections (b := 2 * R * b) (by positivity)
  intro e he
  let f := fun r => (⟪e, payoff r⟫_ℝ + R) / (2 * R)
  have hU := scalar_statistic_eq U P hP ρ hρ payoff e R hR.ne'
  have hV := scalar_statistic_eq V P hP τ hτ payoff e R hR.ne'
  change 2 * R * observedRecordExpectation U P ρ f = _ at hU
  change 2 * R * observedRecordExpectation V P τ f = _ at hV
  have hdiff : 2 * R *
      (observedRecordExpectation U P ρ f - observedRecordExpectation V P τ f) =
        ⟪e, recordResponse U P ρ payoff⟫_ℝ - ⟪e, recordResponse V P τ payoff⟫_ℝ := by
    rw [mul_sub, hU, hV]
    ring
  rw [inner_sub_right, ← hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * R)]
  exact mul_le_mul_of_nonneg_left (h f (scalar_statistic_mem payoff hR hp e he)) (by positivity)

/-- With at most `T` calls along any branch, the vector response changes by at most twice
the payoff radius times `T` times the operator norm change of the oracle. -/
theorem record_response_sub_le_budget (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R)
    {T : ℕ} (hT : observedQueryBudget P ≤ T) :
    ‖recordResponse U P ρ payoff - recordResponse V P ρ payoff‖ ≤
      2 * R * ((T : ℝ) * ‖(U : Matrix (Fin d) (Fin d) ℂ) - V‖) := by
  apply response_sub_le U V P hP ρ ρ htrace htrace payoff
    (b := (T : ℝ) * ‖(U : Matrix (Fin d) (Fin d) ℂ) - V‖) hR (by positivity) hp
  intro f hf
  have hh := observed_record_oracle_hybrid U V U.property V.property P hP ρ hρ f hf
  rw [htrace, mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (norm_nonneg _))

/-- The expected query count on either oracle can replace the worst-case budget. Taking the
minimum allows the cheaper of the two executions to control the response difference. -/
theorem record_response_sub_le_expected (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R) :
    ‖recordResponse U P ρ payoff - recordResponse V P ρ payoff‖ ≤
      2 * R * (min (mixedExpectedQueries U P ρ) (mixedExpectedQueries V P ρ) *
        ‖(U : Matrix (Fin d) (Fin d) ℂ) - V‖) := by
  have hcost : 0 ≤ min (mixedExpectedQueries U P ρ) (mixedExpectedQueries V P ρ) :=
    le_min (amplitude_expected_queries_nonneg U P ρ hρ)
      (amplitude_expected_queries_nonneg V P ρ hρ)
  apply response_sub_le U V P hP ρ ρ htrace htrace payoff hR
    (mul_nonneg hcost (norm_nonneg _)) hp
  intro f hf
  rw [min_mul_of_nonneg _ _ (norm_nonneg _)]
  apply le_min
  · rw [mul_comm]
    exact amplitude_record_expected_hybrid U V U.property V.property P hP ρ hρ f hf
  · rw [abs_sub_comm, ← norm_sub_rev (V : Matrix (Fin d) (Fin d) ℂ) (↑U), mul_comm]
    exact amplitude_record_expected_hybrid V U V.property U.property P hP ρ hρ f hf

/-- At fixed oracle, mixed preparation error changes the vector response by at most the
payoff radius times the trace norm distance of the two trace-one preparations. -/
theorem record_response_sub_le_trace_norm (U : Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ τ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef)
    (htraceρ : (trace ρ).re = 1) (htraceτ : (trace τ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R) :
    ‖recordResponse U P ρ payoff - recordResponse U P τ payoff‖ ≤ R * traceNorm (ρ - τ) := by
  have h := response_sub_le U U P hP ρ τ htraceρ htraceτ payoff hR
    (b := traceNorm (ρ - τ) / 2) (div_nonneg (traceNorm_nonneg _) (by norm_num)) hp
    (fun f hf => observed_record_input_error U U.property P hP ρ τ hρ hτ
      (htraceρ.trans htraceτ.symm) f hf)
  convert h using 1
  ring

omit [InnerProductSpace ℝ E] in
/-- A pair of targets separated by more than two error radii forces separation of the
computed responses. This estimate also converts a response budget into an error lower bound. -/
private theorem target_gap_le {a b u v : E} {ε C : ℝ}
    (ha : ‖u - a‖ ≤ ε) (hb : ‖v - b‖ ≤ ε) (h : ‖u - v‖ ≤ C) :
    ‖a - b‖ ≤ 2 * ε + C := by
  calc
    ‖a - b‖ = ‖(a - u) + (u - v) + (v - b)‖ := by abel_nf
    _ ≤ ‖(a - u) + (u - v)‖ + ‖v - b‖ := norm_add_le _ _
    _ ≤ (‖a - u‖ + ‖u - v‖) + ‖v - b‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 2 * ε + C := by rw [norm_sub_rev a u]; linarith

/-- On a fixed family of hidden inputs, uniform error `ε` and worst-case query budget
`T` constrain every target pair by its operator norm access distance. The radius and
accuracy are shared over the full input family. -/
theorem target_gap_le_error_add_budget (A : UnitaryAccess X d) (F : X → E)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R ε : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R)
    {T : ℕ} (hT : observedQueryBudget P ≤ T)
    (hε : ∀ x, ‖recordResponse (A x) P ρ payoff - F x‖ ≤ ε) (x y : X) :
    ‖F x - F y‖ ≤ 2 * ε + 2 * R * ((T : ℝ) * ‖(A x : Matrix (Fin d) (Fin d) ℂ) - A y‖) :=
  target_gap_le (hε x) (hε y) (record_response_sub_le_budget (A x) (A y) P hP ρ
    hρ htrace payoff hR hp hT)

/-- For any pair of hidden inputs, the larger of the two response errors is at least
half the target separation minus the payoff radius times the query budget and the
operator norm access distance. The estimate includes zero queries and coincident oracles. -/
theorem worst_pair_error_ge (A : UnitaryAccess X d) (F : X → E)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R)
    {T : ℕ} (hT : observedQueryBudget P ≤ T) (x y : X) :
    ‖F x - F y‖ / 2 - R * ((T : ℝ) * ‖(A x : Matrix (Fin d) (Fin d) ℂ) - A y‖) ≤
      max ‖recordResponse (A x) P ρ payoff - F x‖ ‖recordResponse (A y) P ρ payoff - F y‖ := by
  have h := target_gap_le (le_max_left _ _) (le_max_right _ _)
    (record_response_sub_le_budget (A x) (A y) P hP ρ hρ htrace payoff hR hp hT)
    (a := F x) (b := F y)
  linarith

/-- A fixed hard pair gives a numerical lower bound on the branch budget of every
protocol with uniform error at most `ε`. The access distance must be positive. -/
theorem query_budget_ge_of_accurate (A : UnitaryAccess X d) (F : X → E)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R ε : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R)
    {T : ℕ} (hT : observedQueryBudget P ≤ T)
    (hε : ∀ x, ‖recordResponse (A x) P ρ payoff - F x‖ ≤ ε) (x y : X)
    (hA : 0 < ‖(A x : Matrix (Fin d) (Fin d) ℂ) - A y‖) :
    (‖F x - F y‖ - 2 * ε) / (2 * R * ‖(A x : Matrix (Fin d) (Fin d) ℂ) - A y‖) ≤ (T : ℝ) := by
  apply (div_le_iff₀ (by positivity)).2
  have h := target_gap_le_error_add_budget A F P hP ρ hρ htrace payoff hR hp hT hε x y
  ring_nf at h ⊢
  linarith only [h]

/-- If the access distance is positive, every uniformly accurate adaptive protocol
must spend at least the target gap minus twice the error, divided by twice the
payoff radius and the access distance, in expectation on both inputs. -/
theorem expected_queries_ge_of_accurate (A : UnitaryAccess X d) (F : X → E)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → E) {R ε : ℝ} (hR : 0 < R) (hp : ∀ h, ‖payoff h‖ ≤ R)
    (hε : ∀ x, ‖recordResponse (A x) P ρ payoff - F x‖ ≤ ε) (x y : X)
    (hA : 0 < ‖(A x : Matrix (Fin d) (Fin d) ℂ) - A y‖) :
    (‖F x - F y‖ - 2 * ε) / (2 * R * ‖(A x : Matrix (Fin d) (Fin d) ℂ) - A y‖) ≤
      min (mixedExpectedQueries (A x) P ρ) (mixedExpectedQueries (A y) P ρ) := by
  apply (div_le_iff₀ (by positivity)).2
  have h := target_gap_le (hε x) (hε y)
    (record_response_sub_le_expected (A x) (A y) P hP ρ hρ htrace payoff hR hp)
  ring_nf at h ⊢
  linarith only [h]

end Qatlib.Concepts.ResponseBound.AdaptiveBound
