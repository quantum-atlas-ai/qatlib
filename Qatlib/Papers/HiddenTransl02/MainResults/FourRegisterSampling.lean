/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HiddenTransl02.MainResults.FourierSamplingPair
public import Qatlib.Papers.HiddenTransl02.MainResults.Section3.HiddenTranslationElementaryAbelian
public import Mathlib.LinearAlgebra.Span.Basic
public import Qatlib.Papers.HiddenTransl02.MainResults.Section4.SelfReducibility

@[expose] public section

/-!
# Sampling with two answer registers

The two-answer oracle in [FriedlEtAl2014], Corollary 3.6, records
`(f_b(x), f_{1-b}(-x))`. A Fourier transform and a Hadamard are then applied
to the two input registers. We count calls to this paired oracle and abstract
matrix gates. The analysis concerns single samples and set-level coset correction.
-/

namespace Qatlib.Papers.HiddenTransl02.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Papers.HiddenTransl02.MainResults.FourierSamplingPair
open Qatlib.Papers.HiddenTransl02.MainResults.Section4
open scoped BigOperators ComplexConjugate Pointwise

variable {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype S] [DecidableEq S]

/-- The pair of answers used to combine the two translation oracles. -/
def answerPair (f₀ f₁ : G → S) (x : G) (b : Bool) : S × S :=
  if b then (f₁ x, f₀ (-x)) else (f₀ x, f₁ (-x))

omit [Fintype G] [DecidableEq G] [Fintype S] [DecidableEq S] in
/-- The two answers have the same collision relation as the original injective pair. -/
theorem answerPair_translate (f₀ f₁ : G → S) (u : G)
    (h : ∀ x, f₁ (x + u) = f₀ x) (x : G) :
    answerPair f₀ f₁ (x + u) true = answerPair f₀ f₁ x false := by
  have hn : -(x + u) + u = -x := by abel
  change (f₁ (x + u), f₀ (-(x + u))) = (f₀ x, f₁ (-x))
  rw [h x, ← h (-(x + u)), hn]

/-- The two input registers and two answer registers. -/
abbrev SamplingReg (G S : Type*) := (G × Bool) × (S × S)

/-- Reversible paired lookup which swaps the zeros with the answers in each label register. -/
def pairedLookup (zero : S) (f₀ f₁ : G → S) (p : SamplingReg G S) : SamplingReg G S :=
  let a := answerPair f₀ f₁ p.1.1 p.1.2
  (p.1, Equiv.swap zero a.1 p.2.1, Equiv.swap zero a.2 p.2.2)

omit [Fintype G] [DecidableEq G] [Fintype S] in
/-- Applying the paired lookup twice restores all four registers. -/
theorem pairedLookup_involutive (zero : S) (f₀ f₁ : G → S) :
    Function.Involutive (pairedLookup zero f₀ f₁) := by
  intro p
  simp [pairedLookup]

/-- The oracle matrix for the paired lookup. -/
def pairedOracle (zero : S) (f₀ f₁ : G → S) : Matrix (SamplingReg G S) (SamplingReg G S) ℂ :=
  permMatrix (pairedLookup zero f₀ f₁)

/-- The source Fourier sampling word after the two input registers have been set to uniform. -/
noncomputable def samplingWord (e : G ≃ AddChar G ℂ) : Circuit (SamplingReg G S) :=
  [Step.query, Step.gate (TensorGate (TensorGate (fourierGate e) Hadamard) 1)]

/-- The initial state has a uniform input and both of the answer registers set to zero. -/
noncomputable def samplingInit (G : Type*) [Fintype G] (zero : S) : QState (SamplingReg G S) :=
  TensorState (TensorState (Uniform G) (Uniform Bool)) (Ket (zero, zero))

/-- The paired oracle and Fourier gate are unitary; a run costs one paired query and one gate. -/
theorem sampling_word_resources (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S) :
    pairedOracle zero f₀ f₁ ∈ Matrix.unitaryGroup (SamplingReg G S) ℂ ∧
    IsUnitaryCircuit (samplingWord (S := S) e) ∧
    QueryCount (samplingWord (S := S) e) = 1 ∧ GateCount (samplingWord (S := S) e) = 1 := by
  refine ⟨permMatrix_unitary (pairedLookup_involutive zero f₀ f₁), ?_, rfl, rfl⟩
  have hU : TensorGate (TensorGate (fourierGate e) Hadamard)
      (1 : Matrix (S × S) (S × S) ℂ) ∈ Matrix.unitaryGroup (SamplingReg G S) ℂ :=
    tensorGate_unitary (tensorGate_unitary (fourierGate_unitary e) hadamard_unitary)
      (Submonoid.one_mem _)
  simp [samplingWord, hU]

/-- The state at the end of the four-register sampling word is normalized. -/
theorem sampling_run_normalized (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S) :
    Normalized (Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero)) := by
  obtain ⟨horacle, hword, _, _⟩ := sampling_word_resources e zero f₀ f₁
  exact normalized_run _ horacle _ hword (normalized_tensorState
    (normalized_tensorState (normalized_uniform Fintype.card_pos)
      (normalized_uniform Fintype.card_pos)) (normalized_ket _))

/-- The answer registers after the query have the two oracle values, with the input amplitude
unchanged. -/
theorem pairedOracle_on_uniform (zero : S) (f₀ f₁ : G → S) (x : G) (b : Bool)
    (a : S × S) :
    ApplyGate (pairedOracle zero f₀ f₁) (samplingInit G zero) ((x,b),a) =
      if a = answerPair f₀ f₁ x b then Uniform G x * Uniform Bool b else 0 := by
  rw [pairedOracle, applyGate_permMatrix (pairedLookup_involutive zero f₀ f₁)]
  have hswap (y t : S) : Equiv.swap zero y t = zero ↔ t = y := by
    constructor
    · intro h
      simpa using congrArg (Equiv.swap zero y) h
    · rintro rfl
      simp
  simp [samplingInit, TensorState, pairedLookup, Ket, hswap, Prod.ext_iff]

/-- A gate tensored with the identity applies separately within each answer-label slice. -/
private theorem applyGate_answer_slice {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (U : Matrix I I ℂ) (ψ : QState (I × A)) (i : I) (a : A) :
    ApplyGate (TensorGate U 1) ψ (i,a) = ∑ j, U i j * ψ (j,a) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The circuit amplitude at a fixed pair of answer labels receives one term from each bit. -/
theorem sampling_amplitude (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S)
    (hf₀ : Function.Injective f₀) (u : G) (hu : ∀ x, f₁ (x + u) = f₀ x)
    (y x : G) (c : Bool) :
    Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero)
        ((y,c),answerPair f₀ f₁ x false) =
      conj (pairAmplitude e u y c x) := by
  classical
  let a := answerPair f₀ f₁ x false
  have hfalse (z : G) : (a = answerPair f₀ f₁ z false) ↔ z = x := by
    constructor
    · intro hh
      apply hf₀
      exact (congrArg Prod.fst hh).symm
    · rintro rfl
      rfl
  have htrue (z : G) : (a = answerPair f₀ f₁ z true) ↔ z = x + u := by
    have he : (z - u) + u = z := sub_add_cancel z u
    conv_lhs => rw [← he]
    rw [answerPair_translate f₀ f₁ u hu, hfalse, sub_eq_iff_eq_add]
  change ApplyGate (TensorGate (TensorGate (fourierGate e) Hadamard) 1)
    (ApplyGate (pairedOracle zero f₀ f₁) (samplingInit G zero)) ((y,c),a) = _
  rw [applyGate_answer_slice, Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [tensorGate_apply, pairedOracle_on_uniform, hfalse, htrue, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hscale := fourierScale_mul_self (G := G)
  have htwo : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← pow_two, sqrt2_sq]
  have huG (z : G) : Uniform G z = fourierScale G := rfl
  have huB (b : Bool) : Uniform Bool b = (Real.sqrt 2 : ℂ)⁻¹ := rfl
  cases c <;> simp only [fourierGate, Matrix.submatrix_apply, fourierMatrix, id_eq, Hadamard,
    Matrix.of_apply, huG, huB, pairAmplitude, signOfBit, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul, mul_neg, AddChar.map_add_eq_mul,
    map_mul, map_add, map_inv₀, map_ofNat, map_one, map_neg, map_natCast] <;>
    rw [mul_inv, ← hscale, ← htwo] <;> ring

/-- On the answer-label range, the Born weight at a frequency and bit equals the source
pair-sampling weight. -/
theorem sampling_range_weight (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S)
    (hf₀ : Function.Injective f₀) (u : G) (hu : ∀ x, f₁ (x + u) = f₀ x)
    (y : G) (c : Bool) :
    (∑ x, ‖Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero)
        ((y,c),answerPair f₀ f₁ x false)‖ ^ 2) = pairProb e u y c := by
  simp [sampling_amplitude e zero f₀ f₁ hf₀ u hu, pairProb]


/-- Labels outside the paired-answer range have zero amplitude after Fourier sampling. -/
theorem sampling_amplitude_off_range (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S)
    (u : G) (hu : ∀ x, f₁ (x + u) = f₀ x) (y : G) (c : Bool) (a : S × S)
    (ha : ∀ x, a ≠ answerPair f₀ f₁ x false) :
    Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero) ((y,c),a) = 0 := by
  have hall (z : G) (b : Bool) : a ≠ answerPair f₀ f₁ z b := by
    cases b
    · exact ha z
    · rw [show z = (z - u) + u from (sub_add_cancel z u).symm,
        answerPair_translate f₀ f₁ u hu]
      exact ha (z - u)
  change ApplyGate (TensorGate (TensorGate (fourierGate e) Hadamard) 1)
    (ApplyGate (pairedOracle zero f₀ f₁) (samplingInit G zero)) ((y,c),a) = 0
  rw [applyGate_answer_slice]
  apply Finset.sum_eq_zero
  rintro ⟨z, b⟩ _
  rw [pairedOracle_on_uniform, ite_eq_right (hall z b), mul_zero]

/-- The state of the actual four-register run has the source Born marginal. -/
theorem sampling_marginal (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S)
    (hf₀ : Function.Injective f₀) (u : G) (hu : ∀ x, f₁ (x + u) = f₀ x)
    (y : G) (c : Bool) :
    ∑ a : S × S, ‖Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero)
        ((y,c),a)‖ ^ 2 = pairProb e u y c := by
  classical
  let embed : G ↪ S × S := ⟨fun x => answerPair f₀ f₁ x false,
    fun _ _ h => hf₀ (congrArg Prod.fst h)⟩
  let w (a : S × S) := ‖Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero)
        ((y,c),a)‖ ^ 2
  calc
    _ = ∑ a ∈ Finset.univ.map embed, w a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hoff (x : G) : a ≠ answerPair f₀ f₁ x false := fun he =>
        ha (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, he.symm⟩)
      simp [w, sampling_amplitude_off_range e zero f₀ f₁ u hu y c a hoff]
    _ = _ := by
      rw [Finset.sum_map]
      exact sampling_range_weight e zero f₀ f₁ hf₀ u hu y c

/-- A counted four-register sample produces an informative bit with probability one half. -/
theorem informative_sample_cost (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S)
    (hf₀ : Function.Injective f₀) (u : G) (hu : ∀ x, f₁ (x + u) = f₀ x) (huz : u ≠ 0) :
    (∑ y : G, ∑ a : S × S,
      ‖Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero)
        ((y,true),a)‖ ^ 2) = 1 / 2 ∧
    QueryCount (samplingWord (S := S) e) = 1 ∧ GateCount (samplingWord (S := S) e) = 1 := by
  simp_rw [sampling_marginal e zero f₀ f₁ hf₀ u hu]
  exact ⟨fourierSampling_outputs_one_prob e u huz, rfl, rfl⟩



/-- One reversible answer write. The bit chooses which argument and which answer register
are used for a single fixed oracle. -/
def singleLookup (zero : S) (label : Bool) (f : G → S) (p : SamplingReg G S) :
    SamplingReg G S :=
  if p.1.2 = label then
    (p.1, Equiv.swap zero (f p.1.1) p.2.1, p.2.2)
  else
    (p.1, p.2.1, Equiv.swap zero (f (-p.1.1)) p.2.2)

omit [Fintype G] [DecidableEq G] [Fintype S] in
/-- A second application of a single answer write restores the input. -/
theorem singleLookup_involutive (zero : S) (label : Bool) (f : G → S) :
    Function.Involutive (singleLookup zero label f) := by
  rintro ⟨⟨x,b⟩,⟨a,d⟩⟩
  by_cases h : b = label <;> simp [singleLookup, h]

omit [Fintype G] [DecidableEq G] [Fintype S] in
/-- Each answer register receives its value from exactly one of the two lookups. -/
theorem pairedLookup_factors (zero : S) (f₀ f₁ : G → S) (p : SamplingReg G S) :
    pairedLookup zero f₀ f₁ p = singleLookup zero false f₀ (singleLookup zero true f₁ p) := by
  obtain ⟨⟨x,b⟩,⟨a,d⟩⟩ := p
  cases b <;> rfl

/-- The same final sampling state is obtained with one query to each separate oracle. -/
theorem sampling_split_run (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S) :
    Run (permMatrix (singleLookup zero true f₁)) (samplingWord e)
      (Run (permMatrix (singleLookup zero false f₀)) [Step.query] (samplingInit G zero)) =
      Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit G zero) := by
  change ApplyGate _ (ApplyGate (permMatrix (singleLookup zero true f₁))
      (ApplyGate (permMatrix (singleLookup zero false f₀)) (samplingInit G zero))) =
    ApplyGate _ (ApplyGate (pairedOracle zero f₀ f₁) (samplingInit G zero))
  congr 1
  funext p
  rw [applyGate_permMatrix (singleLookup_involutive zero true f₁),
    applyGate_permMatrix (singleLookup_involutive zero false f₀), pairedOracle,
    applyGate_permMatrix (pairedLookup_involutive zero f₀ f₁), pairedLookup_factors]

/-- The two separate lookup words use two oracle calls and one abstract Fourier gate. -/
theorem sampling_split_resources (e : G ≃ AddChar G ℂ) (zero : S) (f₀ f₁ : G → S) :
    permMatrix (singleLookup zero false f₀) ∈ Matrix.unitaryGroup (SamplingReg G S) ℂ ∧
    permMatrix (singleLookup zero true f₁) ∈ Matrix.unitaryGroup (SamplingReg G S) ℂ ∧
    QueryCount ([Step.query] : Circuit (SamplingReg G S)) + QueryCount (samplingWord (S := S) e) = 2 ∧
    GateCount ([Step.query] : Circuit (SamplingReg G S)) + GateCount (samplingWord (S := S) e) = 1 :=
  ⟨permMatrix_unitary (singleLookup_involutive zero false f₀),
    permMatrix_unitary (singleLookup_involutive zero true f₁), rfl, rfl⟩
section BinaryRecovery

open Qatlib.Papers.HiddenTransl02.MainResults.Section3

/-- The dot-product homomorphism as a linear map on the input rows. -/
private def translationDot {p n : ℕ} (u : Fin n → ZMod p) :
    (Fin n → ZMod p) →ₗ[ZMod p] ZMod p where
  toAddHom := dotU u
  map_smul' := by
    intro a y
    change (∑ i, (a * y i) * u i) = a * ∑ i, y i * u i
    simp only [Finset.mul_sum, mul_assoc]

/-- A spanning family of dot-product rows determines the translation uniquely. -/
theorem translation_eq_of_spanning_rows {p n : ℕ} (u v : Fin n → ZMod p)
    (rows : Set (Fin n → ZMod p)) (hspan : Submodule.span (ZMod p) rows = ⊤)
    (hrows : ∀ y ∈ rows, dotU u y = dotU v y) : u = v := by
  classical
  funext i
  have hrow : Set.EqOn (translationDot u) (translationDot v) rows := fun y hy => hrows y hy
  have hb : (Pi.single i 1 : Fin n → ZMod p) ∈ Submodule.span (ZMod p) rows := by
    rw [hspan]
    exact Submodule.mem_top
  have h := LinearMap.eqOn_span hrow hb
  change (∑ j, (Pi.single i 1 : Fin n → ZMod p) j * u j) =
    ∑ j, (Pi.single i 1 : Fin n → ZMod p) j * v j at h
  simpa [Pi.single_apply, ite_mul] using h

/-- Solve the binary translation equations, returning an answer precisely for a unique solution. -/
noncomputable def binaryTranslation {n : ℕ} (rows : Set (Fin n → ZMod 2)) :
    Option (Fin n → ZMod 2) := by
  classical
  exact if h : ∃! u, ∀ y ∈ rows, dotU u y = 1 then some (Classical.choose h) else none

/-- Positive-weight informative outcomes of the actual sampler give the correct binary
translation whenever the selected rows span. The character labels use the binary dot product. -/
theorem binary_translation_from_samples {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ AddChar (Fin n → ZMod 2) ℂ) (zero : S)
    (f₀ f₁ : (Fin n → ZMod 2) → S) (hf₀ : Function.Injective f₀) (u : Fin n → ZMod 2)
    (hu : ∀ x, f₁ (x + u) = f₀ x)
    (hchar : ∀ y, memOrthogonal e u y ↔ dotU u y = 0)
    (rows : Set (Fin n → ZMod 2)) (hspan : Submodule.span (ZMod 2) rows = ⊤)
    (hpos : ∀ y ∈ rows, 0 < ∑ a : S × S,
      ‖Run (pairedOracle zero f₀ f₁) (samplingWord e) (samplingInit (Fin n → ZMod 2) zero)
        ((y,true),a)‖ ^ 2) :
    binaryTranslation rows = some u := by
  classical
  have htrue (y : Fin n → ZMod 2) (hy : y ∈ rows) : dotU u y = 1 := by
    have hw := hpos y hy
    rw [sampling_marginal e zero f₀ f₁ hf₀ u hu] at hw
    have hn : dotU u y ≠ 0 := by
      intro hh
      rw [(pairProb_one_eq_zero_iff e u y).2 ((hchar y).2 hh)] at hw
      exact (lt_irrefl 0) hw
    apply (ZMod.val_eq_one (by decide : 1 < 2) _).mp
    have hlt := ZMod.val_lt (dotU u y)
    have hl := ZMod.val_pos.mpr hn
    omega
  have hsol : ∃! v, ∀ y ∈ rows, dotU v y = 1 :=
    ⟨u, htrue, fun v hv => translation_eq_of_spanning_rows v u rows hspan
      (fun y hy => (hv y hy).trans (htrue y hy).symm)⟩
  simp only [binaryTranslation, dite_eq_left hsol, Option.some.injEq]
  exact translation_eq_of_spanning_rows (Classical.choose hsol) u rows hspan
    (fun y hy => ((Classical.choose_spec hsol).1 y hy).trans (htrue y hy).symm)

end BinaryRecovery

section Coset

variable {K Γ : Type*} [Group K] [MulAction K Γ]

/-- A selected output from the normal-subgroup translating search satisfies the correction
equation and determines the corrected target in the stabilizer. -/
theorem correction_from_normal_output (N : Subgroup K) {φ₀ φ₁ : Γ} {u z : K}
    (hu : u • φ₁ = φ₀) {v : K} (hv : v ∈ normalTranslatingSet N φ₀ φ₁ z) :
    v ∈ N ∧ u⁻¹ * (z * v) ∈ MulAction.stabilizer K φ₁ ∧
      z * v = u * (u⁻¹ * (z * v)) := by
  refine ⟨hv.1, ?_, by group⟩
  change (u⁻¹ * (z * v)) • φ₁ = φ₁
  rw [mul_smul, mul_smul, hv.2, smul_inv_smul, ← hu, inv_smul_smul]

/-- Outputs of the normal-subgroup searches reconstruct the whole stabilizer as the union
of their corrected translates, given a representative over each relevant quotient label. -/
theorem reconstruct_from_normal_outputs (N : Subgroup K) {φ₀ φ₁ : Γ} {u : K}
    (hu : u • φ₁ = φ₀)
    (choose : (z : K) → z ∈ ({u} : Set K) * (MulAction.stabilizer K φ₁ : Set K) *
      (N : Set K) → K)
    (hchoose : ∀ z hz, choose z hz ∈ normalTranslatingSet N φ₀ φ₁ z) :
    {x : K | ∃ z, ∃ hz, ∃ k ∈ (MulAction.stabilizer K φ₁ ⊓ N : Subgroup K),
      (u⁻¹ * (z * choose z hz)) * k = x} = (MulAction.stabilizer K φ₁ : Set K) := by
  classical
  let H := MulAction.stabilizer K φ₁
  let A := ({u} : Set K) * (H : Set K) * (N : Set K)
  let σ (z : K) := if hz : z ∈ A then choose z hz else 1
  let τ (z : K) := if hz : z ∈ A then u⁻¹ * (z * choose z hz) else 1
  have hc (z : K) (hz : z ∈ A) := correction_from_normal_output N hu (hchoose z hz)
  have hσ (z : K) : σ z ∈ N := by
    by_cases hz : z ∈ A
    · simpa only [σ, dite_eq_left hz] using (hc z hz).1
    · simp [σ, hz]
  have hτ (z : K) : τ z ∈ H := by
    by_cases hz : z ∈ A
    · simpa only [τ, dite_eq_left hz] using (hc z hz).2.1
    · simp [τ, hz, H]
  have hp (z : K) (hz : z ∈ A) : z * σ z = u * τ z := by
    simpa only [σ, τ, dite_eq_left hz] using (hc z hz).2.2
  calc
    _ = {x : K | ∃ z ∈ A, ∃ k ∈ H ⊓ N, τ z * k = x} := by
      ext x
      change (∃ z, ∃ hz : z ∈ A, ∃ k ∈ H ⊓ N, (u⁻¹ * (z * choose z hz)) * k = x) ↔
        ∃ z ∈ A, ∃ k ∈ H ⊓ N, τ z * k = x
      constructor <;> rintro ⟨z, hz, k, hk, rfl⟩
      · exact ⟨z, hz, k, hk, by simp [τ, hz]⟩
      · exact ⟨z, hz, k, hk, by simp [τ, hz]⟩
    _ = _ := biUnion_correction_eq N H u σ τ hσ hτ hp


/-- The corrected translating coset is read from the normal-subgroup outputs using only
multiplication by the chosen representatives and the intersection subgroup. -/
theorem translating_coset_from_normal_outputs (N : Subgroup K) {φ₀ φ₁ : Γ} {u : K}
    (hu : u • φ₁ = φ₀)
    (choose : (z : K) → z ∈ ({u} : Set K) * (MulAction.stabilizer K φ₁ : Set K) *
      (N : Set K) → K)
    (hchoose : ∀ z hz, choose z hz ∈ normalTranslatingSet N φ₀ φ₁ z) :
    {x : K | ∃ z, ∃ hz, ∃ k ∈ (MulAction.stabilizer K φ₁ ⊓ N : Subgroup K),
      (z * choose z hz) * k = x} =
      (fun h : K => u * h) '' (MulAction.stabilizer K φ₁ : Set K) := by
  have hr := reconstruct_from_normal_outputs N hu choose hchoose
  let H := MulAction.stabilizer K φ₁
  ext x
  constructor
  · rintro ⟨z, hz, k, hk, rfl⟩
    refine ⟨(u⁻¹ * (z * choose z hz)) * k, ?_, by group⟩
    rw [← hr]
    exact ⟨z, hz, k, hk, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    change h ∈ (H : Set K) at hh
    rw [← hr] at hh
    obtain ⟨z, hz, k, hk, he⟩ := hh
    refine ⟨z, hz, k, hk, ?_⟩
    rw [← he]
    group

end Coset

end Qatlib.Papers.HiddenTransl02.MainResults
