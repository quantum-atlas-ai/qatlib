/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAdversary11.PartialCompose.DualSolution.SourceLemma6
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryIteration
public import Qatlib.Concepts.Query.Conversion.ConversionCore.WitnessCompile.FunctionEvaluationAdversaryAlgQuan

@[expose] public section

/-!
# Composition on a partial outer promise

Lemma 6 of [Kimmel2011QuantumAdversary] composes adversary witnesses on the
valid input domain of the outer function. We extend the outer matrix by
zero and show that the weighted composite matrix has support only on the
compatible inner inputs. Compression therefore preserves the objective
and cannot increase a filtered norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace Qatlib.Papers.QAdversary11.PartialCompose

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ENNReal
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.WeightedAdvComposition
open Qatlib.Concepts.ConversionCore.WitnessCompile
open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open Qatlib.Concepts.GramQueryCore.FilteredNorm
open Qatlib.Concepts.GramQueryCore.GammaDuality
open Qatlib.Papers.QAdversary11.PartialCompose.AdversaryIteration
open Qatlib.Papers.QAdversary11.PartialCompose.DualSolution

variable {m : ℕ}

/-- Compatibility uses precisely the source promise on the decoded outer input. -/
abbrev Compatible {X : Type} (S : Finset (Fin m → Bool)) (g : X → Bool) :=
  {p : S × (Fin m → X) // ∀ j, booleanInput p.1.1 j = sourceBooleanSymbol (g (p.2 j))}

/-- Extend the outer adversary by zero on invalid rows and columns. -/
private def zeroExtend (S : Finset (Fin m → Bool)) (A : Matrix S S ℂ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun x y => if hx : x ∈ S then if hy : y ∈ S then A ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

/-- Zero extension of the source witness preserves Hermitian symmetry. -/
private theorem zeroExtend_hermitian {S : Finset (Fin m → Bool)}
    {A : Matrix S S ℂ} (hA : A.IsHermitian) : (zeroExtend S A).IsHermitian := by
  ext x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simpa [zeroExtend, hx, hy, Matrix.conjTranspose_apply] using
      hA.apply (⟨x, hx⟩ : S) (⟨y, hy⟩ : S)
  all_goals simp [zeroExtend, hx, hy, Matrix.conjTranspose_apply]

/-- Extend an outer matrix while preserving its objective and all filtered norms. -/
private theorem zeroExtend_norms {S : Finset (Fin m → Bool)}
    {A : Matrix S S ℂ} (hA : A.IsHermitian) :
    ‖zeroExtend S A‖ = ‖A‖ ∧
      ∀ j, ‖zeroExtend S A ⊙ sourceAlphabetDelta (booleanInput (n := m)) j‖ =
        ‖A ⊙ sourceAlphabetDelta (fun s : S => booleanInput s.val) j‖ := by
  let e : S → (Fin m → Bool) := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hz (y : Fin m → Bool) (hy : ¬ ∃ x, e x = y) (z : Fin m → Bool) :
      zeroExtend S A y z = 0 := by
    have hnot : y ∉ S := fun h => hy ⟨⟨y, h⟩, rfl⟩
    simp [zeroExtend, hnot]
  have hG := zeroExtend_hermitian hA
  constructor
  · have h := norm_submatrix_supported e he (zeroExtend S A) hG hz
    have hsub : (zeroExtend S A).submatrix e e = A := by
      ext x y
      simp [e, zeroExtend, x.property, y.property]
    rwa [hsub, eq_comm] at h
  · intro j
    have hnorm := norm_submatrix_supported e he
      (zeroExtend S A ⊙ sourceAlphabetDelta (booleanInput (n := m)) j)
      (sourceAlphabet_mask_isHermitian (booleanInput (n := m)) (zeroExtend S A) hG j)
      (fun y hy z => by simp [Matrix.hadamard_apply, hz y hy z])
    have hh : (zeroExtend S A ⊙ sourceAlphabetDelta (booleanInput (n := m)) j).submatrix e e =
        A ⊙ sourceAlphabetDelta (fun s : S => booleanInput s.val) j := by
      ext x y
      simp [e, zeroExtend, x.property, y.property, Matrix.hadamard_apply, sourceAlphabetDelta]
    rwa [hh, eq_comm] at hnorm

variable {X : Type} [Fintype X] [DecidableEq X] {n q : ℕ}

/-- The finite admissible domain admits the same dual objective as the zero
extension of a product witness. No assignment outside the promise enters the
result or its query filters. -/
private theorem partial_matrix_lower
    (inner : X → Fin n → Fin (q + 1)) (g : X → Bool) (S : Finset (Fin m → Bool))
    (f : S → Bool) (hm : 0 < m) (A : Matrix S S ℂ) (B : Matrix X X ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAr : ∀ x y, (A x y).im = 0) (hBr : ∀ x y, (B x y).im = 0)
    (hAz : ∀ x y, f x = f y → A x y = 0) (hBz : ∀ x y, g x = g y → B x y = 0)
    (hAf : ∀ j, ‖A ⊙ sourceAlphabetDelta (fun s : S => booleanInput s.val) j‖ ≤ 1)
    (hBf : ∀ k, ‖B ⊙ sourceAlphabetDelta inner k‖ ≤ 1) :
    ENNReal.ofReal ‖A‖ * ENNReal.ofReal ‖B‖ ≤
      sourceAdversary
        (sourceAlphabetDelta (fun p : Compatible S g => sourceIndependentInput inner m p.val.2))
        (fun p => f p.val.1) := by
  by_cases hb0 : ‖B‖ = 0
  · simp [hb0]
  let P := zeroExtend S A
  let H := weightedAdvGamma (fun _ : Fin m => g) (fun _ => false) P (fun _ => B)
  let d := ‖B‖ ^ (m - 1)
  let C := d⁻¹ • H
  let e : Compatible S g → (Fin m → X) := fun p => p.val.2
  let R := C.submatrix e e
  have hdecode (p : Compatible S g) : (fun j => g (e p j)) = p.val.1.val := by
    funext j
    exact sourceBooleanSymbol_injective ((p.property j).symm)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext _ hab
    apply Subtype.ext
    rw [← hdecode a, ← hdecode b, hab]
  have hP := zeroExtend_hermitian hA
  have hH : H.IsHermitian := weightedAdvGamma_isHermitian _ _ _ _ hP (fun _ => hB)
  have hC : C.IsHermitian := hH.smul (IsSelfAdjoint.all _)
  have hR : R.IsHermitian := hC.submatrix e
  obtain ⟨hPnorm, hPfilter⟩ := zeroExtend_norms hA
  have hd : 0 < d := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)) _
  have hPr (x y : Fin m → Bool) : (P x y).im = 0 := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [P, zeroExtend, hx, hy, hAr]
  have hRr (x y : Compatible S g) : (R x y).im = 0 := by
    simp only [R, Matrix.submatrix_apply, C, Matrix.smul_apply, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_im, zero_mul, Complex.ofReal_re, H,
      sourceWeightedAlphabet_real g P B hPr hBr, mul_zero, add_zero]
  have hRz (x y : Compatible S g) (hxy : f x.val.1 = f y.val.1) : R x y = 0 := by
    simp [R, C, H, weightedAdvGamma, P, zeroExtend, hdecode,
      x.val.1.property, y.val.1.property, hAz _ _ hxy]
  have hfilter (j : Fin (m * n)) :
      ‖C ⊙ sourceAlphabetDelta (sourceIndependentInput inner m) j‖ ≤ 1 := by
    rcases hj : finProdFinEquiv.symm j with ⟨p, k⟩
    have hidx : j = finProdFinEquiv (p, k) := by
      rw [← hj]
      exact (finProdFinEquiv.apply_symm_apply j).symm
    rw [hidx]
    simp only [C, Matrix.smul_hadamard, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), H]
    have hlocal : ‖P ⊙ sourceAlphabetDelta (fun bs j => sourceBooleanSymbol (bs j)) p‖ =
        ‖A ⊙ sourceAlphabetDelta (fun a : S => booleanInput a.val) p‖ := hPfilter p
    rw [sourceWeightedAlphabet_filter_norm inner g P B hP hB hBz p k, hlocal]
    have hb :
        ‖A ⊙ sourceAlphabetDelta (fun a : S => booleanInput a.val) p‖ *
          ‖B ⊙ sourceAlphabetDelta inner k‖ * d ≤ d := by
      calc
        _ ≤ (1 * 1) * d := by
          gcongr
          · exact hAf p
          · exact hBf k
        _ = d := by simp
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)).trans
      (by rw [inv_mul_cancel₀ hd.ne'])
  have hRf (j : Fin (m * n)) :
      ‖R ⊙ sourceAlphabetDelta (fun p : Compatible S g => sourceIndependentInput inner m p.val.2) j‖ ≤ 1 := by
    have hh : R ⊙ sourceAlphabetDelta
        (fun p : Compatible S g => sourceIndependentInput inner m p.val.2) j =
        (C ⊙ sourceAlphabetDelta (sourceIndependentInput inner m) j).submatrix e e := by
      rfl
    rw [hh]
    exact (norm_submatrix_injective_le e he _).trans (hfilter j)
  have hrow (x : Fin m → X) (hx : ¬ ∃ y, e y = x) (y : Fin m → X) : C x y = 0 := by
    have hnot : (fun j => g (x j)) ∉ S := by
      intro ht
      exact hx ⟨⟨(⟨fun j => g (x j), ht⟩, x), fun _ => rfl⟩, rfl⟩
    simp [C, H, weightedAdvGamma, P, zeroExtend, hnot]
  have hRn : ‖R‖ = ‖A‖ * ‖B‖ := by
    rw [norm_submatrix_supported e he C hC hrow]
    simp only [C, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), H,
      weightedAdvGamma_norm_eq (fun _ : Fin m => g) (fun _ => false) P (fun _ => B)
        hP (fun _ => hB) (fun _ => hBz), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hpow : ‖B‖ ^ m = d * ‖B‖ := by
      rw [show m = m - 1 + 1 by omega, pow_succ]
    rw [show ‖P‖ = ‖A‖ from hPnorm, hpow]
    field_simp [hd.ne']
  unfold sourceAdversary
  exact le_iSup_of_le ⟨R, hR, hRr, hRz, hRf⟩
    (by rw [hRn, ENNReal.ofReal_mul (norm_nonneg A)])

/-- On a Boolean promise, distinct output values always have a differing
coordinate. This supplies the finite-support side condition for composition. -/
private theorem outer_adversary_finite (S : Finset (Fin m → Bool)) (f : S → Bool) :
    sourceAdversary (sourceAlphabetDelta (fun s : S => booleanInput s.val)) f < ⊤ := by
  rw [sourceAdversary_eq_masked]
  apply (sourceRectValue_finite_iff _ _).mpr
  intro x y hxy
  have hf : f x ≠ f y := by
    intro he
    exact hxy (by simp [gramFunctionEvaluationMatrix, he])
  have hdiff : ∃ j, x.val j ≠ y.val j := by
    by_contra! h
    exact hf (congrArg f (Subtype.ext (funext h)))
  obtain ⟨j, hj⟩ := hdiff
  exact ⟨j, by simp [Matrix.hadamard_apply, sourceAlphabetDelta, booleanInput,
    sourceBooleanSymbol_ne hj, gramFunctionEvaluationMatrix, hf]⟩

/-- The adversary product identity for a partial outer Boolean promise. The
inner inputs may be partial and use an arbitrary finite query alphabet.
Only tuples whose decoded output belongs to the outer promise are indexed
by the composite problem. -/
theorem partial_adversary_composition
    (inner : X → Fin n → Fin (q + 1)) (g : X → Bool)
    (S : Finset (Fin m → Bool)) (f : S → Bool) :
    sourceAdversary
      (sourceAlphabetDelta (fun p : Compatible S g => sourceIndependentInput inner m p.val.2))
      (fun p => f p.val.1) =
      sourceAdversary (sourceAlphabetDelta (fun s : S => booleanInput s.val)) f *
        sourceAdversary (sourceAlphabetDelta inner) g := by
  apply le_antisymm
  · have hrect : sourceRectValue
        (gramFunctionEvaluationMatrix (fun x => sourceBooleanSymbol (g x)))
        (sourceAlphabetDelta inner) = sourceAdversary (sourceAlphabetDelta inner) g := by
      have hh := functionEvaluationNormSandwich X (Fin 2) n q inner
        (fun x => sourceBooleanSymbol (g x))
      dsimp only at hh
      obtain ⟨-, -, h₁, h₂⟩ := hh
      have hfactor : ENNReal.ofReal (2 * (1 - 1 / ((Fintype.card (Fin 2)) : ℝ))) = 1 := by
        norm_num
      rw [hfactor, one_mul] at h₂
      rw [le_antisymm h₂ h₁]
      exact (sourceAdversary_congr_output inner g (fun x => sourceBooleanSymbol (g x))
        (fun x y => ⟨congrArg sourceBooleanSymbol, fun he => sourceBooleanSymbol_injective he⟩)).symm
    have hu := sourceFunctionComposition_upper inner
      (fun x => sourceBooleanSymbol (g x)) (fun s : S => booleanInput s.val) f
      (Or.inl (outer_adversary_finite S f))
    dsimp only at hu
    rwa [hrect] at hu
  · by_cases hm : m = 0
    · subst m
      rw [sourceAdversary_zero_of_constant _ f (fun x y =>
        congrArg f (Subtype.ext (Subsingleton.elim x.val y.val))), zero_mul]
      exact zero_le
    unfold sourceAdversary
    rw [ENNReal.iSup_mul]
    apply iSup_le
    intro A
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro B
    exact partial_matrix_lower inner g S f (Nat.pos_of_ne_zero hm) A.val B.val
      A.property.1 B.property.1 A.property.2.1 B.property.2.1
      A.property.2.2.1 B.property.2.2.1 A.property.2.2.2 B.property.2.2.2

/-- The same promise-restricted product gives a bounded-error quantum query upper
bound under the source adversary algorithm. -/
theorem partial_composition_query_bound
    (inner : X → Fin n → Fin (q + 1)) (g : X → Bool)
    (S : Finset (Fin m → Bool)) (f : S → Bool) :
    ∃ c : ℕ, 0 < c ∧
      sourceFunctionQ (fun p : Compatible S g => sourceIndependentInput inner m p.val.2)
        (fun p => f p.val.1) ≤
        (c : ℝ≥0∞) * (sourceAdversary (sourceAlphabetDelta (fun s : S => booleanInput s.val)) f *
          sourceAdversary (sourceAlphabetDelta inner) g) := by
  obtain ⟨c, hc, h⟩ := functionEvaluationAdversaryAlgorithm
  refine ⟨c, hc, ?_⟩
  have hQ := (h (Compatible S g) Bool (m * n) q
    (fun p => sourceIndependentInput inner m p.val.2) (fun p => f p.val.1)).2.1
  rwa [partial_adversary_composition] at hQ

end Qatlib.Papers.QAdversary11.PartialCompose
