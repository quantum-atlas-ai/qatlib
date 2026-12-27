/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.SeventhOrder
public import Qatlib.Papers.HamLCUSim12.LCUDeferred.NearbyLCUCorrectedAlgebra

@[expose] public section

/-!
# The subtraction outcome and the absolute-weight formula

In [ChildsWiebe2012], Eq. (53) describes the state after a failed subtraction.
For `k = χ = 1` the two sign groups each have a single term. Apply Eq. (3)
with the second node negated. The failure amplitude is proportional to the
sum of the two node outputs. Equation (53) instead weights them according
to the absolute values of the coefficients in Eq. (17).

We use the symmetric Suzuki word of Eq. (11) for the ordered one-qubit
Hamiltonians `2X, 2Z, −2(X+Z)`. On the input `|0⟩`, the two unitary outputs
have different transition probabilities throughout a positive time interval.
The resulting failure state and the normalized absolute-weight sum differ
even up to global phase. The comparison concerns the stated subtraction
circuit. It leaves the inverse estimate for the map defined by Eq. (53)
and the cost of a retry protocol as separate questions.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, pp. 2–5, 11.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open Qatlib.Papers.HamLCUSim12.SeventhOrder
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.SubtractionFailure

/-- The two nodes in Eq. (16) with `k = 1` and `γ = log(256) / 2`.
The ratio of the positive and negative coefficient masses is 65536. -/
theorem node_data :
    Real.exp (Real.log 256 / 2 * (1 + 1)) = 256 ∧
    (∀ q : Fin 2, (multiproductSteps 1 256 q : ℝ) = mNode 1 256 q) ∧
    mCoeff 1 256 0 = -1 / 65535 ∧ mCoeff 1 256 1 = 65536 / 65535 ∧
    mCoeff 1 256 1 / |mCoeff 1 256 0| = 65536 := by
  have h₀ : mCoeff 1 256 0 = -1 / 65535 := by
    unfold mCoeff
    rw [Fin.prod_univ_two]
    norm_num [mNode]
  have h₁ : mCoeff 1 256 1 = 65536 / 65535 := by
    unfold mCoeff
    rw [Fin.prod_univ_two]
    norm_num [mNode]
  refine ⟨?_, ?_, h₀, h₁, ?_⟩
  · rw [show Real.log 256 / 2 * (1 + 1) = Real.log 256 by ring, Real.exp_log (by norm_num)]
  · intro q
    fin_cases q <;> norm_num [multiproductSteps, mNode]
  · norm_num [h₀, h₁]

/-- The output of the symmetric Suzuki word on the zero basis vector,
with `n` repetitions of duration `t / n`. -/
def nodeState (n : ℕ) (t : ℝ) : QState (Fin 2) :=
  suzukiNode generators 0 n t *ᵥ Ket 0

/-- Positive step counts produce unitary nodes for the stated Hamiltonians. -/
theorem node_unitary {n : ℕ} (hn : 0 < n) (t : ℝ) :
    suzukiNode generators 0 n t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [suzukiNode_eq_word_prod]
  exact (recursive_suzuki_actual_simulation_and_cost (Fin 2) generators 0 n t skew_generators hn).1

/-- Definition 1 uses a symmetric base formula with local error of order
three at χ = 1. The Hamiltonian summands here satisfy the uniform bound four. -/
theorem input_data :
    hamiltonians.length = 3 ∧ (∀ A ∈ hamiltonians, A.IsHermitian ∧ ‖A‖ ≤ 4) ∧
    (∀ t, suzukiStep generators 0 (-t) * suzukiStep generators 0 t = 1) ∧
    trotterOrder (fun t => suzukiStep generators 0 t - NormedSpace.exp (t • generators.sum)) 3 :=
  ⟨input_constraints.1, fun A ha => ⟨input_constraints.2.1 A ha, norm_bound A ha⟩,
    suzukiStep_neg_time generators 0, general_trotter_word_order
      (recursiveSuzukiGenerators generators 0) generators.sum 2
      (recursive_suzuki_all_even_order_coefficients (Fin 2) generators 0)⟩

private theorem node_normalized {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Normalized (nodeState n t) :=
  normalized_applyGate (node_unitary hn t) (normalized_ket 0)

private theorem entry_bound (A : Operator 2) :
    ‖A 1 0‖ ≤ ‖A‖ := by
  have h := stateVector_mulVec_norm_le A (Ket 0)
  rw [(normalized_iff_stateVector_norm _).mp (normalized_ket 0), mul_one] at h
  have h₀ : ‖(A *ᵥ Ket 0) 1‖ ≤ ‖A‖ :=
    (PiLp.norm_apply_le (stateVector (A *ᵥ Ket 0)) 1).trans h
  simpa [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using h₀

variable {t : ℝ}

private theorem tail_bound (ht : 0 < t) (hs : t ≤ 1 / 10^12) :
    defectTail (recursiveSuzukiGenerators generators 0) 0 1 t ≤ t^3 / 16 := by
  let M := suzukiMass (recursiveSuzukiGenerators generators 0)
  have h₀ : 0 ≤ M := general_trotter_mass_nonneg _
  have h₁ : M ≤ 12 := by
    have h := recursive_mass_bound generators 0
    norm_num at h
    exact h.trans base_cubic_data.2.1
  have hx : t*M ≤ t*12 := mul_le_mul_of_nonneg_left h₁ ht.le
  have he : Real.exp (t*M) ≤ 2 := by
    refine (Real.exp_le_exp.mpr (show t*M ≤ 1/2 by linarith)).trans ?_
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1) using 1
    norm_num
  have hu : Real.exp (t*M) * (t*M)^4 ≤ 2*(t*12)^4 :=
    mul_le_mul he (pow_le_pow_left₀ (by positivity) hx _) (by positivity) (by norm_num)
  rw [defectTail, abs_of_pos ht, norm_zero, mul_zero, zero_pow (by decide : 2 * 1 + 2 ≠ 0),
    mul_zero, zero_div, add_zero]
  change Real.exp (t*M) * (t*M)^4 / (↑(Nat.factorial 4) : ℝ) ≤ _
  norm_num [Nat.factorial]
  linarith only [hu, mul_le_mul_of_nonneg_left hs (show 0 ≤ t^3 by positivity),
    show 0 < t^3 by positivity]

private theorem transition_estimate {n : ℕ} (hn : 0 < n) (ht : 0 < t) (hs : t ≤ 1 / 10^12) :
    |‖nodeState n t 1‖ - (t^3 / (n:ℝ)^2) * (4/3)| ≤ t^3 / 16 := by
  have h := suzukiNode_first_defect_expansion generators 0 1 n (by decide) hn t
  rw [stepDefect, base_cubic_data.1, smul_zero, NormedSpace.exp_zero,
    zero_pow (by decide : 2 * 1 + 1 ≠ 0), smul_zero, sub_zero] at h
  have h₀ := (entry_bound _).trans (h.trans (tail_bound ht hs))
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0),
    sub_zero, Matrix.smul_apply] at h₀
  have hc : ‖suzukiSeries (recursiveSuzukiGenerators generators 0) 3 1 0‖ = 4/3 := by
    rw [base_cubic_data.2.2, Matrix.smul_apply]
    norm_num [norm_div, norm_mul]
  have he : nodeState n t 1 = suzukiNode generators 0 n t 1 0 := by
    simp [nodeState, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  have habs := (abs_norm_sub_norm_le _ _).trans h₀
  change |‖suzukiNode generators 0 n t 1 0‖ -
    ‖(t^3 / (n : ℝ)^2) • suzukiSeries (recursiveSuzukiGenerators generators 0) 3 1 0‖| ≤ _ at habs
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t^3 / (n : ℝ)^2),
    hc, ← he] at habs

/-- At every sufficiently small positive time the unsubdivided node has
strictly larger transition amplitude from `|0⟩` to `|1⟩` than the 256-step node. -/
theorem transition_gap (ht : 0 < t) (hs : t ≤ 1 / 10^12) :
    ‖nodeState 256 t 1‖ < ‖nodeState 1 t 1‖ := by
  have hu := (abs_le.mp (transition_estimate (n := 256) (by decide) ht hs)).2
  have hl := (abs_le.mp (transition_estimate (n := 1) (by decide) ht hs)).1
  norm_num at hu hl
  linarith only [hu, hl, show 0 < t^3 by positivity]

private def detPair (v w : QState (Fin 2)) := v 0 * w 1 - v 1 * w 0

private theorem node_det_ne (ht : 0 < t) (hs : t ≤ 1 / 10^12) :
    detPair (nodeState 256 t) (nodeState 1 t) ≠ 0 := by
  let v := nodeState 256 t
  let w := nodeState 1 t
  have ha : ∑ i, ‖v i‖^2 = 1 := node_normalized (n := 256) (by decide) t
  have hb : ∑ i, ‖w i‖^2 = 1 := node_normalized (n := 1) (by decide) t
  rw [Fin.sum_univ_two] at ha hb
  have h : ‖v 1‖^2 < ‖w 1‖^2 :=
    pow_lt_pow_left₀ (transition_gap ht hs) (norm_nonneg _) (by decide)
  change v 0 * w 1 - v 1 * w 0 ≠ 0
  intro he
  have heq := congrArg (fun z : ℂ => ‖z‖^2) (sub_eq_zero.mp he)
  rw [norm_mul, norm_mul, mul_pow, mul_pow, show ‖v 0‖^2 = 1 - ‖v 1‖^2 by linarith only [ha],
    show ‖w 0‖^2 = 1 - ‖w 1‖^2 by linarith only [hb]] at heq
  linarith only [heq, h]

/-- The actual branch of the one-ancilla circuit. The positive coefficient
belongs to the 256-step node. The one-step node enters with a negative sign. -/
def circuitBranch (b : Bool) (t : ℝ) : QState (Fin 2) := fun x =>
  lemma2OutputCorrected 65536 (suzukiNode generators 0 256 t)
    (-suzukiNode generators 0 1 t) (Ket 0) (fun _ => b, x)

/-- Numerator of Eq. (53) on the same input and the same two nodes. -/
def absoluteOutput (t : ℝ) : QState (Fin 2) :=
  multiproductOp generators 0 (fun q => |mCoeff 1 256 q|) (multiproductSteps 1 256) t *ᵥ Ket 0

private theorem output_formula (C : Fin 2 → ℝ) (t : ℝ) :
    multiproductOp generators 0 C (multiproductSteps 1 256) t *ᵥ Ket 0 =
      (C 0 : ℂ) • nodeState 1 t + (C 1 : ℂ) • nodeState 256 t := by
  rw [multiproductOp, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Complex.coe_smul, Complex.coe_smul]
  rfl

/-- On success, the circuit applies the signed sum of Eq. (15) scaled
by the inverse absolute coefficient mass. -/
theorem success_formula (t : ℝ) :
    circuitBranch false t = (65535/65537 : ℂ) •
      (multiproductOp generators 0 (mCoeff 1 256) (multiproductSteps 1 256) t *ᵥ Ket 0) := by
  rw [output_formula, node_data.2.2.1, node_data.2.2.2.1]
  funext x
  rw [circuitBranch, (lemma2OutputCorrected_formula 65536 (by norm_num) _ _ _).1]
  simp only [nodeState, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  push_cast
  ring

/-- On failure the two coefficients agree, including their common sign. -/
theorem failure_formula (t : ℝ) :
    circuitBranch true t = (-256/65537 : ℂ) • (nodeState 256 t + nodeState 1 t) := by
  have hsqrt : Real.sqrt 65536 = 256 := by
    rw [show (65536 : ℝ) = 256^2 by norm_num, Real.sqrt_sq (by norm_num)]
  funext x
  rw [circuitBranch, (lemma2OutputCorrected_formula 65536 (by norm_num) _ _ _).2, hsqrt]
  simp only [nodeState, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- The absolute coefficients in Eq. (53) have ratio 65536 to 1. -/
theorem absolute_formula (t : ℝ) :
    absoluteOutput t = (1/65535 : ℂ) • nodeState 1 t +
      (65536/65535 : ℂ) • nodeState 256 t := by
  rw [absoluteOutput, output_formula]
  norm_num [node_data.2.2.1, node_data.2.2.2.1]

private theorem det_ne (ht : 0 < t) (hs : t ≤ 1 / 10^12) :
    detPair (circuitBranch true t) (absoluteOutput t) ≠ 0 := by
  have he : detPair (circuitBranch true t) (absoluteOutput t) =
      (256/65537 : ℂ) * detPair (nodeState 256 t) (nodeState 1 t) := by
    rw [failure_formula, absolute_formula]
    simp only [detPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact mul_ne_zero (by norm_num) (node_det_ne ht hs)

private theorem not_proportional {v w : QState (Fin 2)} (h : detPair v w ≠ 0)
    (z : ℂ) : v ≠ z • w := by
  intro he
  apply h
  rw [he]
  simp only [detPair, Pi.smul_apply, smul_eq_mul]
  ring

private theorem positive_mass {v : QState (Fin 2)} (h : v ≠ 0) :
    0 < MeasureProb v Finset.univ := by
  rw [← stateVector_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (mt (stateVector_eq_zero_iff _).mp h)) _

private theorem normalize_det {v w : QState (Fin 2)} (hv : 0 < MeasureProb v Finset.univ)
    (hw : 0 < MeasureProb w Finset.univ) (h : detPair v w ≠ 0) :
    detPair (PostMeasure v Finset.univ) (PostMeasure w Finset.univ) ≠ 0 := by
  have he : detPair (PostMeasure v Finset.univ) (PostMeasure w Finset.univ) =
      (Real.sqrt (MeasureProb v Finset.univ) : ℂ)⁻¹ *
      (Real.sqrt (MeasureProb w Finset.univ) : ℂ)⁻¹ * detPair v w := by
    simp only [detPair, PostMeasure, collapse_apply, Finset.mem_univ, ite_true]
    ring
  rw [he]
  have h₀ : (Real.sqrt (MeasureProb v Finset.univ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hv).ne'
  have h₁ : (Real.sqrt (MeasureProb w Finset.univ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hw).ne'
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero h₀) (inv_ne_zero h₁)) h

/-- The two unnormalized vectors are not proportional for any complex factor. -/
theorem failure_not_proportional (ht : 0 < t) (hs : t ≤ 1 / 10^12) (z : ℂ) :
    circuitBranch true t ≠ z • absoluteOutput t :=
  not_proportional (det_ne ht hs) z

/-- The actual reading of the subtraction flag has positive probability.
Both vectors admit normalization, and even multiplying the state in Eq. (53)
by an arbitrary complex scalar cannot produce the conditional failure state. -/
theorem eq53_counterexample (ht : 0 < t) (hs : t ≤ 1 / 10^12) :
    0 < lemma2FailureProbCorrected 65536 (suzukiNode generators 0 256 t)
      (-suzukiNode generators 0 1 t) (Ket 0) ∧
    Normalized (PostMeasure (circuitBranch true t) Finset.univ) ∧
    Normalized (PostMeasure (absoluteOutput t) Finset.univ) ∧
    ∀ z : ℂ, PostMeasure (circuitBranch true t) Finset.univ ≠
      z • PostMeasure (absoluteOutput t) Finset.univ := by
  have h := det_ne ht hs
  have hv : 0 < MeasureProb (circuitBranch true t) Finset.univ := by
    apply positive_mass
    intro he
    apply h
    simp [he, detPair]
  have hw : 0 < MeasureProb (absoluteOutput t) Finset.univ := by
    apply positive_mass
    intro he
    apply h
    simp [he, detPair]
  refine ⟨?_, normalized_postMeasure hv, normalized_postMeasure hw,
    not_proportional (normalize_det hv hw h)⟩
  unfold lemma2FailureProbCorrected MeasureProb
  rw [Finset.sum_product, lemma2FailSet, Finset.sum_singleton]
  exact hv

end Qatlib.Papers.HamLCUSim12.SubtractionFailure
