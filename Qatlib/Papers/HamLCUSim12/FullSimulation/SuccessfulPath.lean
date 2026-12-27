/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.Iteration
public import Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed.Readout
public import Qatlib.Concepts.Linear.Access.BlockEncoding.Postselection
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability

@[expose] public section

/-!
# The all-success path of the signed multi-product circuit

In the procedure of [ChildsWiebe2012], the path that completes `r` segments
on the first `r` attempts never invokes a recovery circuit. Each segment
starts with fresh zero ancillas and the conditional system state from the
preceding measurement. Its conditional probability is a Born mass of
`cwOutputCorrected`. Multiplying these masses cancels the intermediate
normalizations. The same path results when the addition flags are measured
first and the subtraction bit second. No independence of the trials is needed.

For the three original Suzuki nodes `1, 2, 512` we bound this path's probability
and its state error from estimates on the repeated operator. The estimates
are explicit hypotheses. Other paths and the error of an averaged output
state are outside this calculation.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1,
  pp. 2–3, 5 and 12, Theorem 3, Definition 1 and Lemma 11.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.SeventhOrder
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation.SuccessfulPath

section Circuit

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Measure every ancilla and retain the system on the all-zero outcome.
The two components are its probability and the resulting system state. -/
def readout (k : ℕ) (φ : QState ((Fin (k+1) → Bool) × I)) : ℝ × QState I :=
  let S := ({cwZero k} ×ˢ Finset.univ : Finset ((Fin (k+1) → Bool) × I))
  (MeasureProb φ S, fun x => PostMeasure φ S (cwZero k, x))

/-- Repeat the signed circuit with fresh ancillas along the all-zero path.
The accumulated weight multiplies the successive conditional Born masses.
After an impossible outcome the weight remains zero. -/
def run (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) : ℕ → ℝ × QState I
  | 0 => (1, ψ)
  | r+1 =>
    let prev := run k c U ψ r
    let next := readout k (cwOutputCorrected k c U prev.2)
    (prev.1 * next.1, next.2)

/-- Read the addition flags first and the final subtraction bit second, as
on p. 3. The successful readout retains the product of the two probabilities
and the system state after the two projections. -/
def stagedReadout (k : ℕ) (c : Fin (k+1) → ℝ)
    (φ : QState ((Fin (k+1) → Bool) × I)) : ℝ × QState I :=
  let S := Readout.additionsPassed k c ×ˢ (Finset.univ : Finset I)
  let T := (Readout.finalBitSet k c)ᶜ ×ˢ (Finset.univ : Finset I)
  let after := PostMeasure φ S
  (MeasureProb φ S * MeasureProb after T, fun x => PostMeasure after T (cwZero k, x))

private theorem successive_projections (φ : QState I) (S T : Finset I) :
    MeasureProb φ S * MeasureProb (PostMeasure φ S) T = MeasureProb φ (S ∩ T) ∧
    PostMeasure (PostMeasure φ S) T = PostMeasure φ (S ∩ T) := by
  rcases (measureProb_nonneg φ S).eq_or_lt with hz | hs
  · have hi : MeasureProb φ (S ∩ T) = 0 :=
      le_antisymm ((measureProb_mono φ Finset.inter_subset_left).trans hz.ge)
        (measureProb_nonneg _ _)
    rw [← hz, postMeasure_eq_zero_of_measureProb_eq_zero hz.symm, hi,
      postMeasure_eq_zero_of_measureProb_eq_zero hi, zero_mul]
    refine ⟨rfl, ?_⟩
    funext i
    simp [PostMeasure, collapse_apply]
  refine ⟨postMeasure_chain_rule hs T, ?_⟩
  have hn : (Real.sqrt (MeasureProb φ S) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hs).ne'
  have he : (Real.sqrt (MeasureProb (PostMeasure φ S) T) : ℂ) =
      (Real.sqrt (MeasureProb φ (S ∩ T)) : ℂ) / (Real.sqrt (MeasureProb φ S) : ℂ) := by
    rw [measureProb_postMeasure hs, Real.sqrt_div (measureProb_nonneg _ _), Complex.ofReal_div]
  funext i
  change (Real.sqrt (MeasureProb (PostMeasure φ S) T) : ℂ)⁻¹ *
    Collapse (PostMeasure φ S) T i = _
  rw [he, collapse_apply]
  by_cases ht : i ∈ T
  · rw [ite_eq_left ht]
    by_cases hi : i ∈ S
    · simp only [PostMeasure, collapse_apply, hi, Finset.mem_inter, ht, and_self, ite_true]
      rw [inv_div, div_eq_mul_inv]
      calc
        _ = ((Real.sqrt (MeasureProb φ S) : ℂ)⁻¹ * (Real.sqrt (MeasureProb φ S) : ℂ)) *
            ((Real.sqrt (MeasureProb φ (S ∩ T)) : ℂ)⁻¹ * φ i) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
    · simp [PostMeasure, collapse_apply, hi]
  · simp [PostMeasure, collapse_apply, ht]

/-- The sequential readout and the all-zero projection have identical
joint mass and conditional system state, including zero-weight outcomes. -/
theorem staged_readout (k : ℕ) (c : Fin (k+1) → ℝ)
    (φ : QState ((Fin (k+1) → Bool) × I)) :
    stagedReadout k c φ = readout k φ := by
  let S := Readout.additionsPassed k c ×ˢ (Finset.univ : Finset I)
  let T := (Readout.finalBitSet k c)ᶜ ×ˢ (Finset.univ : Finset I)
  have he : S ∩ T = {cwZero k} ×ˢ Finset.univ := by
    ext ⟨z, x⟩
    simp only [S, T, Readout.additionsPassed, Readout.finalBitSet, Finset.mem_inter,
      Finset.mem_product, Finset.mem_univ, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, and_true, true_and]
    constructor
    · rintro ⟨(rfl | rfl), hz⟩
      · rfl
      · simp [Readout.subtractionFlag] at hz
    · rintro rfl
      simp [cwZero]
  obtain ⟨hp, hs⟩ := successive_projections φ S T
  rw [he] at hp hs
  unfold stagedReadout readout
  exact Prod.ext hp (funext fun x => congrFun hs (cwZero k, x))

/-- The joint success mass is the probability of passing the additions
times one minus the conditional subtraction failure probability. -/
theorem success_probability (k : ℕ) (c : Fin (k+1) → ℝ)
    (U : Fin (k+1) → Matrix I I ℂ) (ψ : QState I) :
    (readout k (cwOutputCorrected k c U ψ)).1 =
      Readout.passProbability k c U ψ * (1 - Readout.conditionalProbability k c U ψ) := by
  have hne : cwZero k ≠ Readout.subtractionFlag k c := by
    intro he
    have h := congrFun he (cwControlBit k c)
    simp [cwZero, Readout.subtractionFlag] at h
  have hpass : Readout.passProbability k c U ψ = (readout k (cwOutputCorrected k c U ψ)).1 +
      Readout.jointProbability k c U ψ := by
    simp only [Readout.passProbability, Readout.additionsPassed, Readout.jointProbability,
      readout, MeasureProb, Finset.sum_product, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
      Finset.sum_singleton]
  have h₀ : 0 ≤ (readout k (cwOutputCorrected k c U ψ)).1 := measureProb_nonneg _ _
  have h₁ : 0 ≤ Readout.jointProbability k c U ψ := measureProb_nonneg _ _
  have h₂ : 0 ≤ Readout.passProbability k c U ψ := measureProb_nonneg _ _
  rcases h₂.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    linarith
  rw [Readout.conditional_eq_ratio k c U ψ hp, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  linarith

/-- One attempt with the ordered measurement of the addition and subtraction bits. -/
def stagedStep (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (prev : ℝ × QState I) : ℝ × QState I :=
  let next := stagedReadout k c (cwOutputCorrected k c U prev.2)
  (prev.1 * next.1, next.2)

/-- For any number of successful segments, the two-stage measurement
procedure realizes the probability and terminal state computed by `run`. -/
theorem staged_run (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) (r : ℕ) :
    (stagedStep k c U)^[r] (1, ψ) = run k c U ψ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stagedStep, staged_readout, run]

private theorem readout_eq (k : ℕ) (φ : QState ((Fin (k+1) → Bool) × I)) :
    let y : QState I := fun x => φ (cwZero k, x)
    readout k φ = (‖stateVector y‖ ^ 2, PostMeasure y Finset.univ) := by
  intro y
  have hp : MeasureProb φ ({cwZero k} ×ˢ Finset.univ) = MeasureProb y Finset.univ := by
    rw [MeasureProb, Finset.sum_product, Finset.sum_singleton]
    rfl
  rw [readout, stateVector_norm_sq]
  apply Prod.ext
  · exact hp
  · funext x
    simp only [PostMeasure, hp]
    simp [collapse_apply, y]

omit [DecidableEq I] in
private theorem scaled_norm (a : ℝ) (ha : 0 < a) (y : QState I) :
    ‖stateVector (a • y)‖ = a * ‖stateVector y‖ := by
  change ‖a • stateVector y‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]

private theorem post_scaled (a : ℝ) (ha : 0 < a) (y : QState I) :
    PostMeasure (a • y) Finset.univ = PostMeasure y Finset.univ := by
  rw [postMeasure_univ_eq_smul, postMeasure_univ_eq_smul, scaled_norm a ha, smul_smul,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

private theorem telescope (V : Matrix I I ℂ) (L : ℝ) (hL : 0 < L)
    (r : ℕ) (y : QState I) :
    let u := L⁻¹ • (V *ᵥ PostMeasure y Finset.univ)
    (‖stateVector y‖^2 / L^(2*r) * ‖stateVector u‖^2, PostMeasure u Finset.univ) =
      (‖stateVector (V *ᵥ y)‖^2 / L^(2*(r+1)), PostMeasure (V *ᵥ y) Finset.univ) := by
  dsimp only
  by_cases hy : y = 0
  · simp [hy, postMeasure_univ_eq_smul, stateVector]
  have hnorm : 0 < ‖stateVector y‖ := norm_pos_iff.mpr (mt (stateVector_eq_zero_iff y).mp hy)
  have hscale : 0 < L⁻¹ * ‖stateVector y‖⁻¹ := by positivity
  rw [postMeasure_univ_eq_smul y, Matrix.mulVec_smul, smul_smul,
    scaled_norm _ hscale, post_scaled _ hscale, Nat.mul_succ, pow_add]
  congr 1
  field_simp

/-- Exact joint probability and final state after `r` all-zero outcomes.
The product uses the original signed matrix and the absolute coefficient mass.
The formula also covers a branch of zero weight. -/
theorem run_formula (k : ℕ) (hk : 1 ≤ k) (c : Fin (k+1) → ℝ)
    (U : Fin (k+1) → Matrix I I ℂ) (hU : ∀ q, U q ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0)
    (ψ : QState I) (hψ : Normalized ψ) (r : ℕ) :
    let V := ∑ q, c q • U q
    let L := ∑ q, |c q|
    let y := V ^ r *ᵥ ψ
    run k c U ψ r = (‖stateVector y‖^2 / L^(2*r), PostMeasure y Finset.univ) := by
  intro V L
  have hL : 0 < L := by
    exact Finset.sum_pos (fun q _ => abs_pos.mpr (hc q)) Finset.univ_nonempty
  have hsel (φ : QState I) :
      (fun x => cwOutputCorrected k c U φ (cwZero k, x)) = L⁻¹ • (V *ᵥ φ) := by
    funext x
    rw [theorem3LCUFiberCorrected k I hk U hU c hc hp hn φ x,
      Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  dsimp only
  induction r with
  | zero =>
    have hnψ := (normalized_iff_stateVector_norm ψ).mp hψ
    simp [run, postMeasure_univ_eq_smul, hnψ]
  | succ r ih =>
    rw [run, ih]
    dsimp only
    rw [readout_eq, pow_succ' V, ← Matrix.mulVec_mulVec]
    dsimp only
    rw [hsel]
    exact telescope V L hL r (V ^ r *ᵥ ψ)

/-- A unitary implementation gives a genuine probability for every prefix.
The weights are nonincreasing, and every positive-weight prefix retains
a normalized conditional system state. -/
theorem run_valid (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hu : cwProtocolCorrected k c U ∈ Matrix.unitaryGroup _ ℂ)
    (ψ : QState I) (hψ : Normalized ψ) (r : ℕ) :
    let path := run k c U ψ r
    path.1 ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < path.1 → Normalized path.2) ∧
      ∀ m ≤ r, path.1 ≤ (run k c U ψ m).1 := by
  dsimp only
  induction r with
  | zero =>
    simp [run, hψ]
  | succ r ih =>
    let prev := run k c U ψ r
    let φ := cwOutputCorrected k c U prev.2
    let next := readout k φ
    have h₀ : 0 ≤ prev.1 := ih.1.1
    have h₁ : 0 ≤ next.1 := measureProb_nonneg φ _
    have hpost : 0 < next.1 → Normalized next.2 := by
      unfold next
      rw [readout_eq]
      dsimp only
      rw [stateVector_norm_sq]
      exact fun hm => normalized_postMeasure hm
    have hle : prev.1 * next.1 ≤ prev.1 := by
      rcases h₀.eq_or_lt with he | hp
      · rw [← he, zero_mul]
      have hφ : Normalized φ := normalized_applyGate hu
        (normalized_tensorState (normalized_ket _) (ih.2.1 hp))
      have hw : next.1 ≤ 1 := measureProb_le_one hφ _
      exact mul_le_of_le_one_right h₀ hw
    rw [run]
    dsimp only
    refine ⟨⟨mul_nonneg h₀ h₁, hle.trans ih.1.2⟩, ?_, ?_⟩
    · intro hp
      exact hpost (pos_of_mul_pos_right hp h₀)
    · intro m hm
      rcases hm.eq_or_lt with he | hl
      · subst m
        rw [run]
      · exact hle.trans (ih.2.2 m (Nat.le_of_lt_succ hl))

end Circuit

/-- The three recursive Suzuki words implementing the SELECT branches. -/
def gates (t : ℝ) (q : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  suzukiNode generators 1 (multiproductSteps 2 512 q) t

/-- The weights of Eq. (17) have the indicated absolute mass, full support
and both signs. -/
theorem weight_data :
    (∑ q, |mCoeff 2 512 q|) = 196613 / 196605 ∧
    (∀ q, mCoeff 2 512 q ≠ 0) ∧ (∃ q, 0 < mCoeff 2 512 q) ∧
    (∃ q, mCoeff 2 512 q < 0) := by
  have hw (q : Fin 3) : mCoeff 2 512 q =
      ![(1:ℝ)/(3*(512^2-1)), -16/(3*(512^2-4)), 512^4/((512^2-1)*(512^2-4))] q := by
    unfold mCoeff
    rw [Fin.prod_univ_three]
    fin_cases q <;> norm_num [mNode]
  refine ⟨?_, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · rw [Fin.sum_univ_three]
    norm_num [hw]
  · intro q
    rw [hw]
    fin_cases q <;> norm_num
  · rw [hw]
    norm_num
  · rw [hw]
    norm_num

/-- Each branch and the circuit used in every segment are unitary. -/
theorem circuit_unitary (t : ℝ) :
    (∀ q, gates t q ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    cwProtocolCorrected 2 (mCoeff 2 512) (gates t) ∈ Matrix.unitaryGroup _ ℂ := by
  have hu (q : Fin 3) : gates t q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [gates, suzukiNode_eq_word_prod]
    exact (recursive_suzuki_actual_simulation_and_cost (Fin 2) generators 1 _ t
      skew_generators ((node_conditions (N := 512) (by decide)).1 q)).1
  obtain ⟨_, hc, hp, hn⟩ := weight_data
  exact ⟨hu, cwProtocolCorrected_unitary _ _ _ hu hc hp hn⟩

/-- The all-zero path of the actual three-node circuit on the zero basis state. -/
theorem measured_path (t : ℝ) (r : ℕ) :
    let y := printedStep 512 t ^ r *ᵥ Ket 0
    run 2 (mCoeff 2 512) (gates t) (Ket 0) r =
      (‖stateVector y‖^2 / (196613/196605 : ℝ)^(2*r), PostMeasure y Finset.univ) := by
  obtain ⟨hL, hc, hp, hn⟩ := weight_data
  have h := run_formula 2 (by decide) (mCoeff 2 512) (gates t) (circuit_unitary t).1
    hc hp hn (Ket 0) (normalized_ket 0) r
  dsimp only at h
  rw [hL] at h
  exact h

/-- A simple logarithmic bound on the absolute mass of the three coefficients. -/
theorem log_weight : 2 * Real.log (196613 / 196605) < 1/26 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 196613/196605 by norm_num)]

private theorem probability_floor (r : ℕ) (hr : 104 ≤ r) :
    Real.exp (-(r : ℝ) / 13) < (1/2 : ℝ)^2 / (196613 / 196605 : ℝ)^(2*r) := by
  have hr' : (104 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have h : -(r : ℝ)/13 + ((2*r : ℕ) : ℝ) * Real.log (196613/196605) + Real.log 4 < 0 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left log_weight.le (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hexp := Real.exp_lt_one_iff.mpr h
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_nat_mul,
    Real.exp_log (by norm_num)] at hexp
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith

private theorem norm_bounds (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ‖A - 1‖ ≤ 1/2) :
    1/2 ≤ ‖stateVector (A *ᵥ Ket 0)‖ ∧ ‖stateVector (A *ᵥ Ket 0)‖ ≤ 2 := by
  have h₀ := (normalized_iff_stateVector_norm _).mp (normalized_ket (0 : Fin 2))
  have h₁ := stateVector_mulVec_norm_le (A - 1) (Ket 0)
  rw [h₀, mul_one, Matrix.sub_mulVec, Matrix.one_mulVec] at h₁
  have h₂ : ‖stateVector (A *ᵥ Ket 0) - stateVector (Ket 0)‖ ≤ 1/2 :=
    h₁.trans hA
  have h₃ := (abs_norm_sub_norm_le _ _).trans h₂
  rw [h₀, abs_le] at h₃
  constructor <;> linarith

private theorem off_diagonal (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hclose : ‖A - 1‖ ≤ 1/2) (hoff : 2*ε < ‖A 1 0‖) :
    ε < ‖PostMeasure (A *ᵥ Ket 0) Finset.univ 1‖ := by
  obtain ⟨hl, hu⟩ := norm_bounds A hclose
  have hp : 0 < ‖stateVector (A *ᵥ Ket 0)‖ := by linarith
  have he : (A *ᵥ Ket 0) 1 = A 1 0 := by
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [postMeasure_univ_eq_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), he, ← div_eq_inv_mul, lt_div_iff₀ hp]
  nlinarith

private theorem error_up_to_phase (ψ : QState (Fin 2)) (z : ℂ) :
    ‖ψ 1‖ ≤ ‖stateVector ψ - stateVector (z • Ket 0)‖ := by
  have h := PiLp.norm_apply_le (stateVector ψ - stateVector (z • Ket 0)) 1
  simpa [stateVector, Qatlib.Foundations.PureStateMath.Ket] using h

/-- A repeated-operator estimate certifies an inaccurate path whose joint
Born weight exceeds the stated failure tolerance in Lemma 11. The path stops
after the first `r` successful segments, with zero recovery operations. -/
theorem path_violation (t : ℝ) (r : ℕ) (hr : 104 ≤ r) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ‖printedStep 512 t ^ r - 1‖ ≤ 1/2) (hoff : 2*ε < ‖(printedStep 512 t ^ r) 1 0‖) :
    let path := run 2 (mCoeff 2 512) (gates t) (Ket 0) r
    Real.exp (-(r : ℝ) / 13) < path.1 ∧ Normalized path.2 ∧ ε < ‖path.2 1‖ ∧
      ∀ z : ℂ, ε < ‖stateVector path.2 - stateVector (z • Ket 0)‖ := by
  rw [measured_path]
  dsimp only
  have hl := (norm_bounds _ hclose).1
  have he := off_diagonal _ ε hε hclose hoff
  refine ⟨lt_of_lt_of_le (probability_floor r hr) ?_, ?_, he,
    fun z => lt_of_lt_of_le he (error_up_to_phase _ z)⟩
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2) (by positivity)
  · apply normalized_postMeasure
    rw [← stateVector_norm_sq]
    exact pow_pos (by linarith) 2

end Qatlib.Papers.HamLCUSim12.FullSimulation.SuccessfulPath
