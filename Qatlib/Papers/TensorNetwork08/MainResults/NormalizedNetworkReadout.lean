/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TensorNetwork08.MainResults.HadamardTest
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Counted real and imaginary readouts of a normalized contraction

Theorem 3.4 and Appendix A of [AradLandau2010] read a normalized contraction
through two Hadamard experiments. Given the unitary dilation sequence and
its normalized matrix element, the word controls every dilation and
interferes the result with the initial reference. The two ancilla
measurements have the required sign laws and an exact macro budget.

[Fixed source, pp. 34–35](https://arxiv.org/pdf/0805.0040v3#page=34).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexConjugate
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.TensorNetwork08.MainResults.HadamardTest
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLikelihoodConcentration

namespace Qatlib.Papers.TensorNetwork08.MainResults

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The data vectors stored under control values zero and one. -/
def tensorBranchPair (a b : QState I) : QState (Bool × I) :=
  fun p => if p.1 then b p.2 else a p.2

/-- A dilation acts only on the active branch. -/
def controlledDilation (U : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then (if p.1 then U p.2 q.2 else (1 : Matrix I I ℂ) p.2 q.2)
    else 0

private theorem apply_controlled_dilation (U : Matrix I I ℂ) (a b : QState I) :
    ApplyGate (controlledDilation U) (tensorBranchPair a b) = tensorBranchPair a (ApplyGate U b) := by
  funext p
  obtain ⟨c, i⟩ := p
  cases c <;> simp [ApplyGate, controlledDilation, tensorBranchPair, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

private theorem controlled_dilation_unitary (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    controlledDilation U ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.star_eq_conjTranspose] at h
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [Matrix.star_eq_conjTranspose]
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      controlledDilation, Matrix.one_apply]
  · by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix I I ℂ => M i j) h

/-- The word of supplied dilations, counted as one macro each. -/
def dilationWord (Us : List (Matrix I I ℂ)) : Circuit I := Us.map Step.gate

/-- The word controlling every entry of the supplied list. -/
def controlledDilationWord (Us : List (Matrix I I ℂ)) : Circuit (Bool × I) :=
  Us.map (Step.gate ∘ controlledDilation)

private theorem run_controlled_dilations (Us : List (Matrix I I ℂ)) (a b : QState I) :
    Run 1 (controlledDilationWord Us) (tensorBranchPair a b) =
      tensorBranchPair a (Run 1 (dilationWord Us) b) := by
  induction Us generalizing b with
  | nil => rfl
  | cons U Us ih =>
    simp only [controlledDilationWord, dilationWord, List.map_cons, Function.comp_apply, run_gate,
      apply_controlled_dilation]
    exact ih (ApplyGate U b)

/-- A combined known phase and Hadamard analyzer. True is the plus outcome. -/
def tensorAxisGate (z : ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then
    (Real.sqrt 2 : ℂ)⁻¹ * (if q.1 then (if p.1 then z else -z) else 1) else 0

private theorem tensor_axis_apply (z : ℂ) (a b : QState I) (c : Bool) (i : I) :
    ApplyGate (tensorAxisGate z) (tensorBranchPair a b) (c, i) =
      (Real.sqrt 2 : ℂ)⁻¹ * (a i + (if c then z else -z) * b i) := by
  cases c <;> simp [ApplyGate, tensorAxisGate, tensorBranchPair, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, mul_add, mul_assoc, add_comm]

private theorem tensor_axis_unitary (z : ℂ) (hz : ‖z‖ = 1) :
    tensorAxisGate (I := I) z ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hscale : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, hs]
  have hz' : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [Matrix.star_eq_conjTranspose]
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, tensorAxisGate] <;> ring_nf
    · rw [hscale]
      norm_num
    · rw [mul_assoc ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) ((starRingEnd ℂ) z) z, hz', hscale]
      norm_num
  · cases b <;> cases c <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, tensorAxisGate, hij, Ne.symm hij]

/-- Prepare the control, apply the controlled list, and run the chosen ancilla analyzer. -/
def tensorReadoutWord (Us : List (Matrix I I ℂ)) (z : ℂ) : Circuit (Bool × I) :=
  Step.gate (tensorAxisGate 1) :: (controlledDilationWord Us ++ [Step.gate (tensorAxisGate z)])

/-- The readout word is unitary whenever the supplied dilation gates are. -/
theorem tensor_readout_unitary (Us : List (Matrix I I ℂ)) (z : ℂ)
    (hU : IsUnitaryCircuit (dilationWord Us)) (hz : ‖z‖ = 1) :
    IsUnitaryCircuit (tensorReadoutWord Us z) := by
  intro V hV
  rcases List.mem_cons.mp hV with hp | hV
  · rw [Step.gate.inj hp]
    exact tensor_axis_unitary 1 (by simp)
  rcases List.mem_append.mp hV with hc | ha
  · obtain ⟨U, hUmem, heq⟩ := List.mem_map.mp hc
    rw [← Step.gate.inj heq]
    exact controlled_dilation_unitary U (hU U (List.mem_map.mpr ⟨U, hUmem, rfl⟩))
  · have heq : V = tensorAxisGate z := by
      simpa only [List.mem_singleton, Step.gate.injEq] using ha
    rw [heq]
    exact tensor_axis_unitary z hz

/-- Run a test from the inactive control and a basis reference. -/
def tensorReadoutState (Us : List (Matrix I I ℂ)) (z : ℂ) (j : I) : QState (Bool × I) :=
  Run 1 (tensorReadoutWord Us z) (tensorBranchPair (Ket j) 0)

private theorem tensor_prepare_control (j : I) :
    ApplyGate (tensorAxisGate 1) (tensorBranchPair (Ket j) 0) =
      tensorBranchPair ((Real.sqrt 2 : ℂ)⁻¹ • Ket j) ((Real.sqrt 2 : ℂ)⁻¹ • Ket j) := by
  funext ⟨c, i⟩
  rw [tensor_axis_apply]
  simp [tensorBranchPair, smul_eq_mul]

private theorem run_dilation_smul (Us : List (Matrix I I ℂ)) (c : ℂ) (ψ : QState I) :
    Run 1 (dilationWord Us) (c • ψ) = c • Run 1 (dilationWord Us) ψ := by
  induction Us generalizing ψ with
  | nil => rfl
  | cons U Us ih =>
    simp only [dilationWord, List.map_cons, run_gate]
    have h : ApplyGate U (c • ψ) = c • ApplyGate U ψ := Matrix.mulVec_smul U c ψ
    rw [h]
    exact ih (ApplyGate U ψ)

/-- The plus amplitude is the interference term divided by two. -/
theorem tensor_plus_amplitude (Us : List (Matrix I I ℂ)) (z : ℂ) (j i : I) :
    tensorReadoutState Us z j (true, i) =
      (Ket j i + z * Run 1 (dilationWord Us) (Ket j) i) / 2 := by
  rw [tensorReadoutState, tensorReadoutWord, run_gate, tensor_prepare_control,
    run_append, run_gate, run_nil, run_controlled_dilations, run_dilation_smul, tensor_axis_apply]
  simp only [ite_true, Pi.smul_apply, smul_eq_mul]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hscale : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, hs]
  calc _ = (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * (Ket j i + z * Run 1 (dilationWord Us) (Ket j) i) := by ring
       _ = _ := by rw [hscale]; ring

omit [Fintype I] in
/-- Each component uses one controlled macro per dilation and two ancilla gates. -/
theorem tensor_readout_gate_count (Us : List (Matrix I I ℂ)) (z : ℂ) :
    GateCount (tensorReadoutWord Us z) = Us.length + 2 := by
  simp only [tensorReadoutWord, GateCount, gateCount_append]
  have h : GateCount (controlledDilationWord Us) = Us.length := by
    induction Us with
    | nil => rfl
    | cons U Us ih => exact congrArg (fun n : ℕ => n + 1) ih
  rw [h]

/-- The event containing every data state with the positive ancilla outcome. -/
def tensorPlusEvent (I : Type) [Fintype I] : Finset (Bool × I) :=
  Finset.univ.map ⟨fun i => (true, i), fun _ _ h => congrArg Prod.snd h⟩

/-- The plus ancilla event measures the selected quadrature of the actual matrix element. -/
theorem tensor_readout_plus_probability (Us : List (Matrix I I ℂ)) (z : ℂ)
    (j : I) (hU : IsUnitaryCircuit (dilationWord Us)) (hz : ‖z‖ = 1) :
    MeasureProb (tensorReadoutState Us z j) (tensorPlusEvent I) =
      (1 + (z * Run 1 (dilationWord Us) (Ket j) j).re) / 2 := by
  let ψ := Run 1 (dilationWord Us) (Ket j)
  have hnorm : Normalized ψ := hU.normalized_run (Submonoid.one_mem _) (normalized_ket j)
  have hs : (∑ i, Complex.normSq (ψ i)) = 1 := by
    change (∑ i, ‖ψ i‖ ^ 2) = 1 at hnorm
    simpa only [Complex.normSq_eq_norm_sq] using hnorm
  unfold MeasureProb tensorPlusEvent
  rw [Finset.sum_map]
  change (∑ i, ‖tensorReadoutState Us z j (true, i)‖ ^ 2) = _
  simp_rw [tensor_plus_amplitude]
  change (∑ i, ‖(Ket j i + z * ψ i) / 2‖ ^ 2) = (1 + (z * ψ j).re) / 2
  have hterm (i : I) : ‖(Ket j i + z * ψ i) / 2‖ ^ 2 =
      (Complex.normSq (ψ i) + (if i = j then 1 + 2 * (z * ψ j).re else 0)) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_ofNat, Complex.normSq_add]
    have hn : Complex.normSq (z * ψ i) = Complex.normSq (ψ i) := by
      rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq z, hz, one_pow, one_mul]
    rw [hn]
    by_cases hi : i = j
    · subst i
      simp [Complex.conj_re]
      ring
    · norm_num [ket_ne hi, hi]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hs, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]
  ring

/-- Pair two independent batches of sign measurements. -/
def tensorPairedMass (p q : FinDist Bool) (N : ℕ) (bad : (Fin N → Bool) → (Fin N → Bool) → Prop)
    [∀ a b, Decidable (bad a b)] : ℝ :=
  ∑ a, ∑ b, if bad a b then p.probOf a * q.probOf b else 0

private theorem tensor_paired_union (p q : FinDist Bool) {N : ℕ}
    (bad : (Fin N → Bool) → (Fin N → Bool) → Prop) [∀ a b, Decidable (bad a b)]
    (er ei : (Fin N → Bool) → Prop) [DecidablePred er] [DecidablePred ei]
    (h : ∀ a b, bad a b → er a ∨ ei b) :
    tensorPairedMass p q N bad ≤ p.probEvent er + q.probEvent ei := by
  let fr := fun a : Fin N → Bool => if er a then p.probOf a else 0
  let fi := fun b : Fin N → Bool => if ei b then q.probOf b else 0
  calc
    _ ≤ ∑ a, ∑ b, (fr a * q.probOf b + p.probOf a * fi b) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hp : 0 ≤ p.probOf a := Finset.prod_nonneg fun i _ => p.nonneg _
      have hq : 0 ≤ q.probOf b := Finset.prod_nonneg fun i _ => q.nonneg _
      by_cases hb : bad a b
      · rcases h a b hb with ha | hi
        · by_cases hj : ei b <;> simp [fr, fi, hb, ha, hj, mul_nonneg hp hq]
        · by_cases hj : er a <;> simp [fr, fi, hb, hi, hj, mul_nonneg hp hq]
      · by_cases hr : er a <;> by_cases hi : ei b <;>
          simp [fr, fi, hb, hr, hi, mul_nonneg hp hq]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, FinDist.sum_probOf, mul_one]
      rw [← Finset.sum_mul, FinDist.sum_probOf, one_mul]
      simp [fr, fi, FinDist.probEvent, Finset.sum_filter]

private theorem tensor_component_tail (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hbudget : 128 ≤ (N : ℝ) * ε ^ 2) :
    (rademacherDist μ hμ).probEvent (fun ω : Fin N → Bool => ε / 2 ≤ |FinDist.avg spin ω - μ|)
      ≤ 1 / 8 := by
  classical
  let p := rademacherDist μ hμ
  let er := fun ω : Fin N → Bool => μ + ε / 2 ≤ FinDist.avg spin ω
  let ei := fun ω : Fin N → Bool => -μ + ε / 2 ≤ FinDist.avg (fun b => - spin b) ω
  have h₁ := average_upper p spin N (-1) 1 (ε / 2) hN (by norm_num)
    (half_pos hε) spin_mem_range
  have h₂ := average_upper p (fun b => - spin b) N (-1) 1 (ε / 2) hN (by norm_num)
    (half_pos hε) neg_spin_mem_range
  rw [expect_spin] at h₁
  rw [expect_neg_spin] at h₂
  have hsmall : Real.exp (-2 * (N : ℝ) * (ε / 2) ^ 2 / ((1 : ℝ) - (-1)) ^ 2) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by nlinarith)
         _ ≤ _ := by
           rw [Real.exp_neg]
           rw [one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 16)]
           linarith [Real.add_one_le_exp (16 : ℝ)]
  apply (probEvent_mono p (F := fun ω => er ω ∨ ei ω) ?_).trans
    ((probEvent_or_le p er ei).trans ?_)
  · intro ω hω
    by_cases hpos : 0 ≤ FinDist.avg spin ω - μ
    · left
      rw [abs_of_nonneg hpos] at hω
      change μ + ε / 2 ≤ FinDist.avg spin ω
      linarith
    · right
      rw [abs_of_nonpos (le_of_not_ge hpos)] at hω
      change -μ + ε / 2 ≤ FinDist.avg (fun b => - spin b) ω
      rw [avg_neg_spin]
      linarith
  · exact (add_le_add (h₁.trans hsmall) (h₂.trans hsmall)).trans (by norm_num)

/-- The actual two analyzers measure the real and imaginary components of the normalized
contraction. Independent batches with the given size approximate the complex contraction
with failure probability at most one quarter. -/
theorem normalized_network_readout_budget (Us : List (Matrix I I ℂ))
    (j : I) (hU : IsUnitaryCircuit (dilationWord Us))
    (Δ : ℝ) (hΔ : 0 < Δ) (target : ℂ)
    (htarget : target = (Δ : ℂ) * Run 1 (dilationWord Us) (Ket j) j)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (hbudget : 128 ≤ (N : ℝ) * ε ^ 2) :
    let μ := Run 1 (dilationWord Us) (Ket j) j
    let plus := tensorPlusEvent I
    ∃ hr : μ.re ∈ Set.Icc (-1 : ℝ) 1, ∃ hi : μ.im ∈ Set.Icc (-1 : ℝ) 1,
      MeasureProb (tensorReadoutState Us 1 j) plus = (rademacherDist μ.re hr).prob true ∧
      MeasureProb (tensorReadoutState Us (-Complex.I) j) plus = (rademacherDist μ.im hi).prob true ∧
      tensorPairedMass (rademacherDist μ.re hr) (rademacherDist μ.im hi) N
        (fun a b => Δ * ε ≤ ‖(Δ : ℂ) * ((FinDist.avg spin a : ℂ) +
          (FinDist.avg spin b : ℂ) * Complex.I) - target‖) ≤ 1 / 4 ∧
      N * (GateCount (tensorReadoutWord Us 1) + GateCount (tensorReadoutWord Us (-Complex.I))) =
        2 * N * (Us.length + 2) := by
  classical
  dsimp only
  let ψ := Run 1 (dilationWord Us) (Ket j)
  let μ := ψ j
  have hnorm : Normalized ψ := hU.normalized_run (Submonoid.one_mem _) (normalized_ket j)
  have hμ : ‖μ‖ ≤ 1 := by
    have hs : ‖μ‖ ^ 2 ≤ 1 := hnorm ▸ Finset.single_le_sum
      (fun i _ => sq_nonneg (‖ψ i‖)) (Finset.mem_univ j)
    nlinarith [norm_nonneg μ]
  have hr : μ.re ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((Complex.abs_re_le_norm μ).trans hμ)
  have hi : μ.im ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((Complex.abs_im_le_norm μ).trans hμ)
  refine ⟨hr, hi, ?_, ?_, ?_, ?_⟩
  · rw [tensor_readout_plus_probability Us 1 j hU (by simp)]
    simp [rademacherDist]
  · rw [tensor_readout_plus_probability Us (-Complex.I) j hU (by simp)]
    simp [rademacherDist, Complex.mul_re]
  · apply (tensor_paired_union _ _ _ (fun a => ε / 2 ≤ |FinDist.avg spin a - μ.re|)
        (fun b => ε / 2 ≤ |FinDist.avg spin b - μ.im|) ?_).trans
      ((add_le_add (tensor_component_tail μ.re hr N hN ε hε hbudget)
        (tensor_component_tail μ.im hi N hN ε hε hbudget)).trans (by norm_num))
    intro a b hab
    by_contra h
    push Not at h
    have heq : (Δ : ℂ) * ((FinDist.avg spin a : ℂ) +
        (FinDist.avg spin b : ℂ) * Complex.I) - target =
        (Δ : ℂ) * (((FinDist.avg spin a - μ.re : ℝ) : ℂ) +
          ((FinDist.avg spin b - μ.im : ℝ) : ℂ) * Complex.I) := by
      rw [htarget]
      change _ - (Δ : ℂ) * μ = _
      nth_rw 1 [← Complex.re_add_im μ]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ] at hab
    have hnormle := norm_add_le ((FinDist.avg spin a - μ.re : ℝ) : ℂ)
      (((FinDist.avg spin b - μ.im : ℝ) : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at hnormle
    have hsum := hnormle.trans_lt (add_lt_add h.1 h.2)
    exact (not_lt_of_ge hab) (by simpa using mul_lt_mul_of_pos_left hsum hΔ)
  · rw [tensor_readout_gate_count, tensor_readout_gate_count]
    ring

end Qatlib.Papers.TensorNetwork08.MainResults
