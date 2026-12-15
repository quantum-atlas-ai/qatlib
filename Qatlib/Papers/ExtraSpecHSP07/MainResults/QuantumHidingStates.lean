/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExtraSpecHSP07.MainResults.HidingDensity
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Normalized four-register hiding states

The phase exponents from [IvanyosSanselmeSantha2007], Section 4.2, define complex amplitudes
through the standard additive character. Each sheet has the same finite support cardinality.
The four-register state is normalized, distinct hidden cosets have disjoint support, and
the source witness equations yield equality on each coset. The final controlled right
translations act by a single permutation of the joint basis, starting from a prepared sheet
state. Physical sheet preparation and the abelian solver are separate inputs to the reduction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.ExtraSpecHSP07.MainResults

namespace Qatlib.Papers.ExtraSpecHSP07.MainResults

local notation "Abelianization" => Qatlib.Papers.ExtraSpecHSP07.MainResults.Abelianization

variable {G : Type*} [Group G] {p : ℕ} (S : SheetData G p)

/-- The support condition for four independently translated sheet states. -/
private def sheetSupport (a b x : Fin 4 → G) : Prop :=
  ∀ i, (a i)⁻¹ * (x i * (b i)⁻¹) ∈ S.HZ

/-- The phase function is present at precisely the points of the four-sheet support. -/
private theorem psiParam_ne_none {a b : Fin 4 → G} {u : Fin 4 → ZMod p}
    {x : Fin 4 → G} : S.PsiParam a u b x ≠ none ↔ sheetSupport S a b x := by
  classical
  rw [S.PsiParam_apply]
  split_ifs with h
  · exact iff_of_true (by simp)
      (fun i => S.mem_leftCosetN.mp (S.state_ne_none_iff.mp (h i)))
  · refine iff_of_false (by simp) (fun hx => h ?_)
    exact fun i => S.state_ne_none_iff.mpr (S.mem_leftCosetN.mpr (hx i))

/-- The translated sheet support is in bijection with four copies of the central extension. -/
private def sheetSupportEquiv (a b : Fin 4 → G) :
    (Fin 4 → S.HZ) ≃ {x // sheetSupport S a b x} where
  toFun h := ⟨fun i => a i * h i * b i, fun i => by
    dsimp
    convert (h i).property using 1
    group⟩
  invFun x i := ⟨(a i)⁻¹ * (x.1 i * (b i)⁻¹), x.2 i⟩
  left_inv h := by funext i; apply Subtype.ext; dsimp; group
  right_inv x := by apply Subtype.ext; funext i; dsimp; group

/-- The amplitude for a supported point has a source phase and a constant normalization
factor for the four registers. -/
def sheetAmplitude (e : Option (ZMod p)) : ℂ :=
  letI : NeZero p := ⟨S.prime.ne_zero⟩
  match e with
  | none => 0
  | some t => ((Real.sqrt (Nat.card (Fin 4 → S.HZ) : ℝ))⁻¹ : ℝ) * ZMod.stdAddChar t

/-- The squared magnitude of a supported amplitude is the reciprocal support size. -/
private theorem sheetAmplitude_norm (t : ZMod p) :
    ‖sheetAmplitude S (some t)‖ ^ 2 = (Nat.card (Fin 4 → S.HZ) : ℝ)⁻¹ := by
  have : NeZero p := ⟨S.prime.ne_zero⟩
  simp only [sheetAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ZMod.stdAddChar_apply, Circle.norm_coe,
    mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The source sheet amplitudes before the controlled Weyl translations, or after arbitrary
right translations `b`, on the actual four group registers. -/
def translatedSheetState (a : Fin 4 → G) (u : Fin 4 → ZMod p) (b : Fin 4 → G) :
    QState (Fin 4 → G) := fun x => sheetAmplitude S (S.PsiParam a u b x)

/-- The source hiding state with Weyl right translations in each of the four registers. -/
def quantumSheet (W : WeylData G p) (a : Fin 4 → G) (u : Fin 4 → ZMod p)
    (j : Fin 4 → (ZMod p)ˣ) (g : G) : QState (Fin 4 → G) :=
  translatedSheetState S a u (fun i => W.phi (j i) g)

variable [Fintype G]

/-- Every translated four-register sheet has norm one, with its support counted exactly. -/
theorem normalized_translated_sheet (a : Fin 4 → G) (u : Fin 4 → ZMod p) (b : Fin 4 → G) :
    Normalized (translatedSheetState S a u b) := by
  classical
  let support := Finset.univ.filter (sheetSupport S a b)
  have hsupport (x : Fin 4 → G) : x ∈ support ↔ sheetSupport S a b x := by
    simp [support]
  have hcard : support.card = Nat.card (Fin 4 → S.HZ) := by
    rw [← Fintype.card_of_subtype support hsupport, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (sheetSupportEquiv S a b)).symm
  have hpos : 0 < Nat.card (Fin 4 → S.HZ) := Nat.card_pos
  rw [Normalized]
  calc
    ∑ x, ‖translatedSheetState S a u b x‖ ^ 2 =
        ∑ x ∈ support, (Nat.card (Fin 4 → S.HZ) : ℝ)⁻¹ := by
      change _ = ∑ x ∈ Finset.univ.filter (sheetSupport S a b),
        (Nat.card (Fin 4 → S.HZ) : ℝ)⁻¹
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      have hs := psiParam_ne_none (S := S) (a := a) (b := b) (u := u) (x := x)
      cases he : S.PsiParam a u b x with
      | none =>
        have hx : ¬ sheetSupport S a b x := fun hx => (hs.mpr hx) he
        simp [translatedSheetState, he, sheetAmplitude, hx]
      | some e =>
        have hx : sheetSupport S a b x := hs.mp (by simp [he])
        simp [translatedSheetState, he, sheetAmplitude_norm, hx]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀]
      exact_mod_cast hpos.ne'

omit [Fintype G] in
/-- Supports of the Weyl-translated states can intersect only on the same hidden coset. -/
private theorem relative_mem_of_support {W : WeylData G p} (hz : S.z = W.z)
    (a : Fin 4 → G) (j : Fin 4 → (ZMod p)ˣ) {g g' : G} {x : Fin 4 → G}
    (h : sheetSupport S a (fun i => W.phi (j i) g) x)
    (h' : sheetSupport S a (fun i => W.phi (j i) g') x) : g⁻¹ * g' ∈ S.HZ := by
  have hm := S.HZ.mul_mem (S.HZ.inv_mem (h 0)) (h' 0)
  have he : ((a 0)⁻¹ * (x 0 * (W.phi (j 0) g)⁻¹))⁻¹ *
      ((a 0)⁻¹ * (x 0 * (W.phi (j 0) g')⁻¹)) =
      W.phi (j 0) g * (W.phi (j 0) g')⁻¹ := by group
  change _ ∈ S.HZ at hm
  rw [he, SheetData.phi_mul_inv] at hm
  exact S.inv_mul_mem_iff.mpr ((S.phi_mem_HZ_iff hz (j 0)).mp hm)

/-- For all parameters, states from distinct hidden cosets are orthogonal by disjoint support. -/
theorem quantum_sheet_orthogonal {W : WeylData G p} (hz : S.z = W.z)
    (a : Fin 4 → G) (u : Fin 4 → ZMod p) (j : Fin 4 → (ZMod p)ˣ)
    {g g' : G} (h : g⁻¹ * g' ∉ S.HZ) :
    Inner (quantumSheet S W a u j g) (quantumSheet S W a u j g') = 0 := by
  classical
  rw [inner_apply]
  apply Finset.sum_eq_zero
  intro x _
  let b : Fin 4 → G := fun i => W.phi (j i) g
  let b' : Fin 4 → G := fun i => W.phi (j i) g'
  change starRingEnd ℂ (translatedSheetState S a u b x) *
    translatedSheetState S a u b' x = 0
  have phase_none {c : Fin 4 → G} (hc : ¬ sheetSupport S a c x) :
      S.PsiParam a u c x = none := by
    by_contra hn
    exact hc ((psiParam_ne_none S (a := a) (b := c) (u := u) (x := x)).mp hn)
  by_cases hx : sheetSupport S a b x
  · have hx' : ¬ sheetSupport S a b' x :=
      fun hy => h (relative_mem_of_support S hz a j hx hy)
    simp [translatedSheetState, phase_none hx', sheetAmplitude]
  · simp [translatedSheetState, phase_none hx, sheetAmplitude]

/-- A source witness gives identical states on the same coset and orthogonal unit states on
different cosets, expressed by the exact Gram matrix of Lemma 6. -/
theorem quantum_sheet_gram {W : WeylData G p} (hz : S.z = W.z)
    (a : Fin 4 → G) {u : Fin 4 → ZMod p} {j : Fin 4 → (ZMod p)ˣ}
    (hw : IsWitness p u j) (g g' : G) :
    letI : Decidable (g⁻¹ * g' ∈ S.HZ) := Classical.propDecidable _
    Inner (quantumSheet S W a u j g) (quantumSheet S W a u j g') =
      if g⁻¹ * g' ∈ S.HZ then 1 else 0 := by
  classical
  by_cases h : g⁻¹ * g' ∈ S.HZ
  · have hp := S.hiding_of_appropriate (a := a) hz (S.appropriate_of_witness hz hw)
    have he : quantumSheet S W a u j g = quantumSheet S W a u j g' :=
      congrArg (fun v x => sheetAmplitude S (v x)) ((hp g g').mpr h)
    rw [he, ite_eq_left h]
    exact (normalized_iff_inner_self _).mp (normalized_translated_sheet S a u _)
  · rw [ite_eq_right h]
    exact quantum_sheet_orthogonal S hz a u j h

/-- On a joint basis label, advance the four sheet registers by right multiplication by their
Weyl images of the control. -/
def sheetTranslation (W : WeylData G p) (j : Fin 4 → (ZMod p)ˣ) :
    Equiv.Perm (G × (Fin 4 → G)) where
  toFun q := (q.1, fun i => q.2 i * W.phi (j i) q.1)
  invFun q := (q.1, fun i => q.2 i * (W.phi (j i) q.1)⁻¹)
  left_inv _ := Prod.ext rfl (funext fun _ => mul_inv_cancel_right _ _)
  right_inv _ := Prod.ext rfl (funext fun _ => inv_mul_cancel_right _ _)

/-- The final controlled translations of Theorem 3 as one joint permutation gate. -/
def sheetTranslationCircuit [DecidableEq G] (W : WeylData G p) (j : Fin 4 → (ZMod p)ˣ) :
    Circuit (G × (Fin 4 → G)) :=
  [Step.gate (Equiv.Perm.permMatrix ℂ (sheetTranslation W j).symm)]

/-- From a prepared sheet tensor, one joint permutation gate realizes the controlled hiding
state of Theorem 3, with zero further hiding-oracle calls. -/
theorem controlled_sheet_run [DecidableEq G] (W : WeylData G p)
    (a : Fin 4 → G) (u : Fin 4 → ZMod p) (j : Fin 4 → (ZMod p)ˣ) (g : G) :
    let C := sheetTranslationCircuit W j
    IsUnitaryCircuit C ∧ QueryCount C = 0 ∧ GateCount C = 1 ∧
    Run 1 C (TensorState (Ket g) (translatedSheetState S a u (fun _ => 1))) =
      TensorState (Ket g) (quantumSheet S W a u j g) := by
  dsimp only
  refine ⟨?_, rfl, rfl, ?_⟩
  · rw [sheetTranslationCircuit, isUnitaryCircuit_gate]
    refine ⟨?_, isUnitaryCircuit_nil⟩
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  · rw [sheetTranslationCircuit, run_gate, run_nil, ApplyGate, Matrix.permMatrix_mulVec]
    funext ⟨control, x⟩
    change Ket g control * translatedSheetState S a u
        (fun _ => 1) (fun i => x i * (W.phi (j i) control)⁻¹) =
      Ket g control * quantumSheet S W a u j g x
    by_cases he : control = g
    · subst control
      simp [translatedSheetState, quantumSheet, SheetData.PsiParam_apply]
    · simp [Ket, he]

/-- The coherent state before the measurement of the four Fourier labels in Theorem 3.
Each label is attached to its four prepared, untranslated sheets. -/
def labeledSheetState [NeZero p] (a : Fin 4 → G) :
    QState ((Fin 4 → ZMod p) × (Fin 4 → G)) :=
  fun q => Uniform (Fin 4 → ZMod p) q.1 *
    translatedSheetState S a q.1 (fun _ => 1) q.2

/-- Measuring the label register and discarding the group registers gives exactly the uniform
law on vectors of four residues. -/
theorem labeled_sheet_readout [NeZero p] (a : Fin 4 → G) (A : Finset (Fin 4 → ZMod p)) :
    MeasureProb (labeledSheetState S a) (A ×ˢ Finset.univ) = (A.card : ℝ) / (p : ℝ) ^ 4 := by
  have hmeasure :
      MeasureProb (labeledSheetState S a) (A ×ˢ Finset.univ) =
        MeasureProb (Uniform (Fin 4 → ZMod p)) A := by
    unfold MeasureProb
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    have hnorm := normalized_translated_sheet S a u (fun _ => 1)
    simp only [BornProb, labeledSheetState, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Normalized] at hnorm
    rw [hnorm, mul_one]
  rw [hmeasure, measureProb_uniform, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]

/-- The coherent state from which the four Fourier labels are measured has norm one. -/
theorem normalized_labeled_sheet [NeZero p] (a : Fin 4 → G) :
    Normalized (labeledSheetState S a) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast S.prime.pos
  have h := labeled_sheet_readout S a Finset.univ
  rw [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, div_self (pow_ne_zero _ hp.ne')] at h
  simpa only [MeasureProb, BornProb, Normalized] using h

/-- The good-label probability in the coherent state is at least the source counting bound. -/
theorem good_label_probability [NeZero p] (hp2 : p ≠ 2) (a : Fin 4 → G) :
    ((p - 9 : ℕ) : ℝ) / (2 * (p : ℝ)) ≤
      MeasureProb (labeledSheetState S a) (goodSet p ×ˢ Finset.univ) := by
  have : Fact p.Prime := ⟨S.prime⟩
  rw [labeled_sheet_readout]
  have hcast := (Rat.cast_le (K := ℝ)).mpr (lemma7_probability (p := p) hp2)
  push_cast at hcast
  exact hcast

/-- For a good measured label, the normalized hiding states descend to the abelianization
with the same exact coset Gram matrix. Pulling back the hidden subgroup and filtering with the
original oracle value at the identity recovers the original subgroup. -/
theorem quantum_sheet_reduction {W : WeylData G p} (hz : S.z = W.z)
    (a : Fin 4 → G) {u : Fin 4 → ZMod p} (hgood : IsGoodVector p u)
    {σ : Type*} {f : G → σ} (hf : IsHidingFamily S.H f) :
    ∃ j : Fin 4 → (ZMod p)ˣ,
      (∀ q q' : Abelianization G,
        letI : Decidable (q⁻¹ * q' ∈ S.H.map (abelianizationMap G)) := Classical.propDecidable _
        Inner (quantumSheet S W a u j (Quotient.out q))
            (quantumSheet S W a u j (Quotient.out q')) =
          if q⁻¹ * q' ∈ S.H.map (abelianizationMap G) then 1 else 0) ∧
      {g : G | g ∈ (S.H.map (abelianizationMap G)).comap (abelianizationMap G) ∧
        f g = f 1} = (S.H : Set G) := by
  classical
  obtain ⟨j, hj⟩ := hgood
  refine ⟨j, ?_, ?_⟩
  · intro q q'
    have hout (v : Abelianization G) : abelianizationMap G (Quotient.out v) = v :=
      Quotient.out_eq v
    have he : ((Quotient.out q : G)⁻¹ * Quotient.out q' ∈ S.HZ) ↔
        q⁻¹ * q' ∈ S.H.map (abelianizationMap G) := by
      rw [S.HZ_eq_sup hz, ← comap_map_abelianizationMap, Subgroup.mem_comap, map_mul, map_inv,
        hout, hout]
    rw [quantum_sheet_gram S hz a hj]
    exact if_congr he rfl rfl
  · ext g
    constructor
    · exact fun h => (hf.mem_iff g).mp h.2
    · intro h
      exact ⟨Subgroup.mem_map_of_mem _ h, (hf.mem_iff g).mpr h⟩

end Qatlib.Papers.ExtraSpecHSP07.MainResults
