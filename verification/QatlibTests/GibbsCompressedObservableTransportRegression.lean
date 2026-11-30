/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GibbsSource.SpectralGeom.CompressedObservableTransport

@[expose] public section


set_option warningAsError true
set_option autoImplicit false

/-! Exact matrix consumers, multiplicities, and necessary conditions for
sharp compressed observable spectral transport. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SpectralGeom
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QatlasOpenQuestionTests

private def leftMode : Operator 2 := matUnit 0 1 1
private def rightMode : Operator 2 := matUnit 1 0 1
private noncomputable def firstVector : Operator 2 :=
  (3/5:ℂ) • leftMode+(4/5:ℂ) • rightMode
private noncomputable def secondVector : Operator 2 :=
  (3/5:ℂ) • leftMode-(4/5:ℂ) • rightMode
private noncomputable def firstProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  sourceRankOne firstVector
private noncomputable def secondProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  sourceRankOne secondVector
private noncomputable def sharpEffect : Operator 2 →ₗ[ℂ] Operator 2 :=
  (1/2:ℂ) • sourceRankOne (leftMode+rightMode)

/-- First Vector inner for the stated finite source data. -/
private theorem firstVector_inner : hsInner firstVector firstVector=1 := by
  norm_num [firstVector, leftMode, rightMode, hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
/-- Second Vector inner for the stated finite source data. -/
private theorem secondVector_inner : hsInner secondVector secondVector=1 := by
  norm_num [secondVector, leftMode, rightMode, hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
/-- First Projection idempotent for the stated finite source data. -/
private theorem firstProjection_idempotent (X : Operator 2) :
    firstProjection (firstProjection X)=firstProjection X := by
  change hsInner firstVector (hsInner firstVector X • firstVector) • firstVector =
    hsInner firstVector X • firstVector
  simp only [hsInner_smul_right, firstVector_inner, mul_one]
/-- Second Projection idempotent for the stated finite source data. -/
private theorem secondProjection_idempotent (X : Operator 2) :
    secondProjection (secondProjection X)=secondProjection X := by
  change hsInner secondVector (hsInner secondVector X • secondVector) • secondVector =
    hsInner secondVector X • secondVector
  simp only [hsInner_smul_right, secondVector_inner, mul_one]
/-- Sharp Effect self Adjoint for the stated finite source data. -/
private theorem sharpEffect_selfAdjoint : SourceSelfAdjoint sharpEffect := by
  intro X Y
  change hsInner ((1/2:ℂ) • sourceRankOne (leftMode+rightMode) X) Y=
    hsInner X ((1/2:ℂ) • sourceRankOne (leftMode+rightMode) Y)
  rw [hsInner_smul_left, hsInner_smul_right, sourceRankOne_selfAdjoint]
  norm_num

/-- Fixture ranks for the stated finite source data. -/
private theorem fixture_ranks :
    Module.finrank ℂ (LinearMap.range firstProjection)=1 ∧
    Module.finrank ℂ (LinearMap.range secondProjection)=1 := by
  have hp := sourceTrace_eq_finrank_range firstProjection firstProjection_idempotent
  have hr := sourceTrace_eq_finrank_range secondProjection secondProjection_idempotent
  rw [firstProjection, sourceTrace_rankOne, firstVector_inner, Complex.one_re] at hp
  rw [secondProjection, sourceTrace_rankOne, secondVector_inner, Complex.one_re] at hr
  exact ⟨by exact_mod_cast hp.symm, by exact_mod_cast hr.symm⟩

/-- Fixture norm identity for the stated finite source data. -/
private theorem fixture_norm_identity (X : Operator 2) :
    (hsInner (firstProjection X-secondProjection X)
      (firstProjection X-secondProjection X)).re=
      (24/25:ℝ)^2*(Complex.normSq (X 0 1)+Complex.normSq (X 1 0)) := by
  simp [firstProjection, secondProjection, firstVector, secondVector,
    sourceRankOne, leftMode, rightMode, hsInner, matUnit_apply, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Fixture norm bound for the stated finite source data. -/
private theorem fixture_norm_bound (X : Operator 2) :
    (hsInner (firstProjection X-secondProjection X)
      (firstProjection X-secondProjection X)).re≤
      (24/25:ℝ)^2*(hsInner X X).re := by
  rw [fixture_norm_identity]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [hsInner_self_re_sum, Fin.sum_univ_two]
  have h0 := Complex.normSq_nonneg (X 0 0)
  have h1 := Complex.normSq_nonneg (X 1 1)
  linarith

/-- Sharp Effect form for the stated finite source data. -/
private theorem sharpEffect_form (X : Operator 2) :
    (hsInner X (sharpEffect X)).re=(1/2:ℝ)*Complex.normSq (X 0 1+X 1 0) := by
  simp [sharpEffect, sourceRankOne, leftMode, rightMode, hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Sharp Effect lower for the stated finite source data. -/
private theorem sharpEffect_lower (X : Operator 2) :
    0*(hsInner X X).re≤(hsInner X (sharpEffect X)).re := by
  rw [zero_mul, sharpEffect_form]
  exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

/-- Sharp Effect upper for the stated finite source data. -/
private theorem sharpEffect_upper (X : Operator 2) :
    (hsInner X (sharpEffect X)).re≤1*(hsInner X X).re := by
  rw [sharpEffect_form, one_mul]
  simp only [hsInner_self_re_sum, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((X 0 1).re-(X 1 0).re),
    sq_nonneg ((X 0 1).im-(X 1 0).im),
    sq_nonneg (X 0 0).re, sq_nonneg (X 0 0).im,
    sq_nonneg (X 1 1).re, sq_nonneg (X 1 1).im]

/-- First constant for the stated finite source data. -/
private theorem first_constant (X : Operator 2) (hX : firstProjection X=X) :
    (hsInner X (sharpEffect X)).re=(49/50:ℝ)*(hsInner X X).re := by
  rw [← hX]
  simp [firstProjection, firstVector, sharpEffect, sourceRankOne, leftMode, rightMode,
    hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Second constant for the stated finite source data. -/
private theorem second_constant (X : Operator 2) (hX : secondProjection X=X) :
    (hsInner X (sharpEffect X)).re=(1/50:ℝ)*(hsInner X X).re := by
  rw [← hX]
  simp [secondProjection, secondVector, sharpEffect, sourceRankOne, leftMode, rightMode,
    hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

/-- First ordered value for the stated finite source data. -/
private theorem first_ordered_value :
    sourceOrderedEigenvalue (sourceLiftedCompression firstProjection sharpEffect 3)
      (sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
        (sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0=49/50 := by
  apply sourceLiftedCompression_ordered_eq_of_constant_range
    firstProjection sharpEffect (sourceRankOne_selfAdjoint firstVector)
    sharpEffect_selfAdjoint firstProjection_idempotent (by norm_num) first_constant
  simp [fixture_ranks.1]

/-- Second ordered value for the stated finite source data. -/
private theorem second_ordered_value :
    sourceOrderedEigenvalue (sourceLiftedCompression secondProjection sharpEffect 3)
      (sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
        (sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0=1/50 := by
  apply sourceLiftedCompression_ordered_eq_of_constant_range
    secondProjection sharpEffect (sourceRankOne_selfAdjoint secondVector)
    sharpEffect_selfAdjoint secondProjection_idempotent (by norm_num) second_constant
  simp [fixture_ranks.2]

/-- The genuine lowest eigenvalues of two rank-one compressions attain the
sharp sine-angle constant, at 49/50 and 1/50. -/
private theorem gcot_sharp_ordered_values :
    |sourceOrderedEigenvalue (sourceLiftedCompression firstProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0-
      sourceOrderedEigenvalue (sourceLiftedCompression secondProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0|=24/25 := by
  rw [first_ordered_value, second_ordered_value]
  norm_num

/-- The sharp finite matrix fixture consumes the actual ordered theorem. -/
private theorem gcot_sharp_ordered_consumer :
    |sourceOrderedEigenvalue (sourceLiftedCompression firstProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0-
      sourceOrderedEigenvalue (sourceLiftedCompression secondProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0|≤24/25 := by
  have h := source_compressedObservable_ordered_transport
    firstProjection secondProjection sharpEffect
    (sourceRankOne_selfAdjoint firstVector) (sourceRankOne_selfAdjoint secondVector)
    sharpEffect_selfAdjoint firstProjection_idempotent secondProjection_idempotent
    (fixture_ranks.1.trans fixture_ranks.2.symm)
    (ε:=24/25) (a:=0) (b:=1) (κ:=3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fixture_norm_bound sharpEffect_lower sharpEffect_upper 0
    (by rw [fixture_ranks.1]; norm_num)
  norm_num only [sub_zero, one_mul] at h
  exact h

/-- The actual sharp fixture also consumes the full lower partial sum theorem. -/
private theorem gcot_sharp_lower_sum_consumer :
    |sourceLowerEigenvalueSum (sourceLiftedCompression firstProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 1-
      sourceLowerEigenvalueSum (sourceLiftedCompression secondProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 1|≤24/25 := by
  have h := source_compressedObservable_lowerSum_transport
    firstProjection secondProjection sharpEffect
    (sourceRankOne_selfAdjoint firstVector) (sourceRankOne_selfAdjoint secondVector)
    sharpEffect_selfAdjoint firstProjection_idempotent secondProjection_idempotent
    (fixture_ranks.1.trans fixture_ranks.2.symm)
    (ε:=24/25) (a:=0) (b:=1) (κ:=3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fixture_norm_bound sharpEffect_lower sharpEffect_upper 1
    (by rw [fixture_ranks.1])
  norm_num only [Nat.cast_one, sub_zero, one_mul] at h
  exact h

private noncomputable def pairProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  sourceRankOne leftMode+sourceRankOne rightMode
/-- Pair Projection apply for the stated finite source data. -/
private theorem pairProjection_apply (X : Operator 2) :
    pairProjection X=X 0 1 • leftMode+X 1 0 • rightMode := by
  simp [pairProjection, sourceRankOne, leftMode, rightMode, hsInner_matUnit_left]
/-- Pair Projection self Adjoint for the stated finite source data. -/
private theorem pairProjection_selfAdjoint : SourceSelfAdjoint pairProjection := by
  intro X Y
  simp only [pairProjection, LinearMap.add_apply, hsInner, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  exact congrArg₂ (·+·) (sourceRankOne_selfAdjoint leftMode X Y)
    (sourceRankOne_selfAdjoint rightMode X Y)
/-- Pair Projection idempotent for the stated finite source data. -/
private theorem pairProjection_idempotent (X : Operator 2) :
    pairProjection (pairProjection X)=pairProjection X := by
  simp [pairProjection_apply, leftMode, rightMode, matUnit_apply]
/-- Pair Projection rank for the stated finite source data. -/
private theorem pairProjection_rank :
    Module.finrank ℂ (LinearMap.range pairProjection)=2 := by
  have ht := sourceTrace_eq_finrank_range pairProjection pairProjection_idempotent
  have he : sourceTrace pairProjection=2 := by
    norm_num [pairProjection, sourceRankOne, leftMode, rightMode, sourceTrace,
      sourceSuperMatrix, hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Fintype.sum_prod_type]
  rw [he] at ht
  exact_mod_cast ht.symm

/-- Zero self Adjoint for the stated finite source data. -/
private theorem zero_selfAdjoint : SourceSelfAdjoint (0 : Operator 2 →ₗ[ℂ] Operator 2) := by
  intro X Y
  simp [hsInner]

/-- A rank-two zero compression has two genuine zero eigenvalues. The closed
count includes both, and the complementary lift contributes none. -/
private theorem gcot_degenerate_zero_count :
    sourceCompressedCount pairProjection 0 pairProjection_selfAdjoint zero_selfAdjoint 1 0=2 := by
  rw [sourceCompressedCount_eq_rank pairProjection 0 pairProjection_selfAdjoint
    zero_selfAdjoint pairProjection_idempotent (by norm_num : (0:ℝ)<1)
    (fun X => by simp [hsInner]), pairProjection_rank]

/-- Gcot degenerate zero ordered for the stated finite source data. -/
private theorem gcot_degenerate_zero_ordered (k : Fin (Fintype.card (Fin 2 × Fin 2))) (hk : k.val<2) :
    sourceOrderedEigenvalue (sourceLiftedCompression pairProjection 0 1)
      (sourceLiftedCompression_selfAdjoint pairProjection 0
        pairProjection_selfAdjoint zero_selfAdjoint 1) k=0 := by
  apply sourceLiftedCompression_ordered_eq_of_constant_range
    pairProjection 0 pairProjection_selfAdjoint zero_selfAdjoint pairProjection_idempotent
    (by norm_num) (fun X _ => by simp [hsInner])
  simpa only [pairProjection_rank] using hk

/-- At angle one, the projected vector can vanish, so normalization and
the projection-induced subspace injection require a strict angle. -/
private theorem gcot_angle_one_projection_zero :
    sourceRankOne rightMode leftMode=0 ∧
    (hsInner (leftMode-sourceRankOne rightMode leftMode)
      (leftMode-sourceRankOne rightMode leftMode)).re=
      (1:ℝ)^2*(hsInner leftMode leftMode).re := by
  norm_num [sourceRankOne, leftMode, rightMode, hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Omitting complementary separation counts the entire ambient zero space
although the actual compressed range has rank zero. -/
private theorem gcot_unseparated_complement_rejected :
    sourceCompressedCount (0 : Operator 2 →ₗ[ℂ] Operator 2) 0
      zero_selfAdjoint zero_selfAdjoint 0 0=4 ∧
    Module.finrank ℂ (LinearMap.range (0 : Operator 2 →ₗ[ℂ] Operator 2))=0 := by
  have hL : sourceLiftedCompression (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 0=0 := by
    ext X i j
    simp [sourceLiftedCompression]
  have hspec (i : Fin 2 × Fin 2) :
      sourceEigenvalues (sourceLiftedCompression (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 0)
        (sourceLiftedCompression_selfAdjoint 0 0 zero_selfAdjoint zero_selfAdjoint 0) i=0 := by
    have h := source_eigenvalues_abs_le_of_norm_bound
      (sourceLiftedCompression (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 0)
      (sourceLiftedCompression_selfAdjoint 0 0 zero_selfAdjoint zero_selfAdjoint 0)
      (ε:=0) le_rfl (fun X => by rw [hL]; simp [hsInner]) i
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  constructor
  · simp [sourceCompressedCount, sourceAtMostModes, hspec]
  · simp

/-- Bounded real quadratic forms alone do not supply a self-adjoint spectrum. -/
theorem gcot_selfAdjoint_required :
    (∀ X : Operator 2, (hsInner X (((Complex.I:ℂ) •
      (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)) X)).re=0) ∧
    ¬ SourceSelfAdjoint ((Complex.I:ℂ) • (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)) := by
  constructor
  · intro X
    change (hsInner X (Complex.I • X)).re=0
    rw [hsInner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, hsInner_self_re]
    ring
  · intro h
    have hf := h leftMode leftMode
    norm_num [leftMode, hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two] at hf
    have him := congrArg Complex.im hf
    norm_num at him


private def upperMode : Operator 2 := matUnit 1 1 1
private noncomputable def actualParent : Operator 2 →ₗ[ℂ] Operator 2 :=
  sourceRankOne leftMode+(2:ℂ) • sourceRankOne rightMode+(10:ℂ) • sourceRankOne upperMode
/-- Actual Parent self Adjoint for the stated finite source data. -/
private theorem actualParent_selfAdjoint : SourceSelfAdjoint actualParent := by
  intro X Y
  simp only [actualParent, LinearMap.add_apply, LinearMap.smul_apply,
    hsInner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, star_ofNat]
  have hW (W : Operator 2) :
      Matrix.trace ((sourceRankOne W X).conjTranspose*Y)=
        Matrix.trace (X.conjTranspose*sourceRankOne W Y) :=
    sourceRankOne_selfAdjoint W X Y
  rw [hW leftMode, hW rightMode, hW upperMode]

private noncomputable def nonorthogonalCoordinates : (Fin 2 → ℂ) →ₗ[ℂ] Operator 2 where
  toFun v := v 0 • leftMode+(v 0+2*v 1) • rightMode
  map_add' u v := by
    ext i j
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' c v := by
    ext i j
    simp only [Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
/-- Nonorthogonal Coordinates apply for the stated finite source data. -/
private theorem nonorthogonalCoordinates_apply (v : Fin 2 → ℂ) :
    nonorthogonalCoordinates v=v 0 • leftMode+(v 0+2*v 1) • rightMode := rfl
/-- Nonorthogonal Coordinates injective for the stated finite source data. -/
private theorem nonorthogonalCoordinates_injective :
    Function.Injective nonorthogonalCoordinates := by
  intro u v h
  have h0 := congrArg (fun X : Operator 2 => X 0 1) h
  have h1 := congrArg (fun X : Operator 2 => X 1 0) h
  simp [nonorthogonalCoordinates_apply, leftMode, rightMode, matUnit_apply] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · change u 1=v 1
    linear_combination (1/2:ℂ)*h1-(1/2:ℂ)*h0
/-- Nonorthogonal Coordinates range for the stated finite source data. -/
private theorem nonorthogonalCoordinates_range :
    LinearMap.range nonorthogonalCoordinates=LinearMap.range pairProjection := by
  apply le_antisymm
  · rintro X ⟨v, rfl⟩
    refine ⟨nonorthogonalCoordinates v, ?_⟩
    simp [pairProjection_apply, nonorthogonalCoordinates_apply,
      leftMode, rightMode, matUnit_apply]
  · rintro X ⟨Y, rfl⟩
    refine ⟨![Y 0 1, (Y 1 0-Y 0 1)/2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonorthogonalCoordinates_apply, pairProjection_apply,
        leftMode, rightMode, matUnit_apply]
    ring

/-- The regression uses the actual nonorthogonal Gram on all complex inputs. -/
private theorem gcot_nonorthogonal_Gram (v : Fin 2 → ℂ) :
    (hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re=
      Complex.normSq (v 0)+Complex.normSq (v 0+2*v 1) := by
  simp [nonorthogonalCoordinates_apply, leftMode, rightMode, hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Gcot nonorthogonal complex coordinate for the stated finite source data. -/
private theorem gcot_nonorthogonal_complex_coordinate :
    hsInner (nonorthogonalCoordinates ![1,0]) (nonorthogonalCoordinates ![0,1])=2 ∧
      nonorthogonalCoordinates ![Complex.I,0]=Complex.I • (leftMode+rightMode) := by
  constructor
  · norm_num [nonorthogonalCoordinates_apply, leftMode, rightMode, hsInner,
      matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [nonorthogonalCoordinates_apply, smul_add]

/-- Actual Parent energy for the stated finite source data. -/
private theorem actualParent_energy (X : Operator 2) :
    (hsInner X (actualParent X)).re=
      Complex.normSq (X 0 1)+2*Complex.normSq (X 1 0)+10*Complex.normSq (X 1 1) := by
  simp [actualParent, sourceRankOne, leftMode, rightMode, upperMode, hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Actual Parent nonneg for the stated finite source data. -/
private theorem actualParent_nonneg (X : Operator 2) :
    0≤(hsInner X (actualParent X)).re := by
  rw [actualParent_energy]
  nlinarith [Complex.normSq_nonneg (X 0 1), Complex.normSq_nonneg (X 1 0),
    Complex.normSq_nonneg (X 1 1)]

/-- Actual Parent kernel for the stated finite source data. -/
private theorem actualParent_kernel (X : Operator 2) (hX : actualParent X=0) :
    ∃ a : ℂ, X=a • matUnit 0 0 1 := by
  have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hX
  have h10 := congrArg (fun Y : Operator 2 => Y 1 0) hX
  have h11 := congrArg (fun Y : Operator 2 => Y 1 1) hX
  simp [actualParent, sourceRankOne, leftMode, rightMode, upperMode,
    hsInner_matUnit_left, matUnit_apply] at h01 h10 h11
  refine ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matUnit_apply, h01, h10, h11]

private noncomputable def actualLowModes : Finset (Fin 2 × Fin 2) :=
  sourcePositiveLowModes actualParent actualParent_selfAdjoint 3

/-- The concrete source parent has exactly two positive eigenmodes below three.
Their multiplicity is certified from the actual trial and complementary blocks. -/
private theorem gcot_actual_low_count : actualLowModes.card=2 := by
  have hcount := source_lowSpectral_count_of_blocks actualParent pairProjection
    actualParent_selfAdjoint pairProjection_selfAdjoint pairProjection_idempotent
    (matUnit 0 0 1)
    (by simp [actualParent, sourceRankOne, leftMode, rightMode, upperMode,
      hsInner_matUnit_left, matUnit_apply])
    (by simp [pairProjection_apply, matUnit_apply])
    actualParent_nonneg
    actualParent_kernel (lam:=2) (μ:=10) (t:=3) (by norm_num) (by norm_num)
    (fun X => by
      rw [actualParent_energy]
      simp [pairProjection_apply, leftMode, rightMode, hsInner, matUnit_apply,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply,
        Complex.mul_re]
      nlinarith [sq_nonneg (X 0 1).re, sq_nonneg (X 0 1).im])
    (fun X hPX hGX => by
      have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hPX
      have h10 := congrArg (fun Y : Operator 2 => Y 1 0) hPX
      simp [pairProjection_apply, leftMode, rightMode, matUnit_apply] at h01 h10
      have h00 : X 0 0=0 := by simpa only [hsInner_matUnit_left, star_one, one_mul] using hGX
      rw [actualParent_energy]
      simp [hsInner_self_re_sum, Fin.sum_univ_two, h01, h10, h00])
  simpa only [actualLowModes, pairProjection_rank] using! hcount

/-- Actual Low Modes separation for the stated finite source data. -/
private theorem actualLowModes_separation
    (i : Fin 2 × Fin 2) (hi : i∉actualLowModes)
    (hne : sourceEigenvalues actualParent actualParent_selfAdjoint i≠0) :
    (1:ℝ)^2≤(sourceEigenvalues actualParent actualParent_selfAdjoint i-3/2)^2 := by
  have hnonneg := sourceEigenvalues_nonneg actualParent actualParent_selfAdjoint
    actualParent_nonneg i
  have hpos : 0<sourceEigenvalues actualParent actualParent_selfAdjoint i :=
    lt_of_le_of_ne hnonneg hne.symm
  have hgt : 3<sourceEigenvalues actualParent actualParent_selfAdjoint i := by
    by_contra h
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, le_of_not_gt h⟩
  nlinarith

/-- Actual Residual for the stated finite source data. -/
private theorem actualResidual (v : Fin 2 → ℂ) :
    (hsInner (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
      (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re=
      (1/2:ℝ)^2*(hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re := by
  rw [gcot_nonorthogonal_Gram]
  simp [actualParent, sourceRankOne, nonorthogonalCoordinates_apply, leftMode, rightMode,
    upperMode, hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- A concrete four-dimensional parent, an actual spectral set, and genuine
nonorthogonal complex coordinates feed every ordered observable consumer. -/
private theorem gcot_nonorthogonal_actual_certificate :
    SourceCompressedObservableTransport pairProjection
      (sourceSpectralCut actualParent actualParent_selfAdjoint actualLowModes)
      pairProjection_selfAdjoint
      (sourceSpectralCut_selfAdjoint actualParent actualParent_selfAdjoint actualLowModes)
      2 (1/2) := by
  have h := source_centeredResidual_compressedObservable_certificate actualParent pairProjection
    actualParent_selfAdjoint pairProjection_selfAdjoint pairProjection_idempotent
    (matUnit 0 0 1) (by simp [pairProjection_apply, matUnit_apply]) actualParent_kernel
    nonorthogonalCoordinates nonorthogonalCoordinates_injective nonorthogonalCoordinates_range
    actualLowModes gcot_actual_low_count (c:=3/2) (ρ:=1/2) (d:=1)
    (by norm_num) (by norm_num) (by norm_num) actualLowModes_separation
    (fun v => by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using (actualResidual v).le)
  simpa only [div_one] using h

/-- Dropping the actual coordinate Gram makes the same concrete residual
certificate false, already at the first coordinate vector. -/
private theorem gcot_identity_Gram_rejected :
    ¬ (∀ v : Fin 2 → ℂ,
      (hsInner (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
        (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re≤
      (1/2:ℝ)^2*(Complex.normSq (v 0)+Complex.normSq (v 1))) := by
  intro h
  have hf := h ![1,0]
  rw [actualResidual, gcot_nonorthogonal_Gram] at hf
  norm_num at hf


/-- Lower Sum one for the stated finite source data. -/
private theorem lowerSum_one
    (L : Operator 2 →ₗ[ℂ] Operator 2) (hL : SourceSelfAdjoint L) :
    sourceLowerEigenvalueSum L hL 1=sourceOrderedEigenvalue L hL 0 := by
  classical
  have hset : (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin 2 × Fin 2)) => i.val<1))={0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      apply Fin.ext
      simpa using (show i.val=0 by omega)
    · intro hi
      subst i
      norm_num
  rw [sourceLowerEigenvalueSum, hset, Finset.sum_singleton]

/-- The first lower partial sum attains the same sharp constant. -/
private theorem gcot_sharp_lower_sum_value :
    |sourceLowerEigenvalueSum (sourceLiftedCompression firstProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 1-
      sourceLowerEigenvalueSum (sourceLiftedCompression secondProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 1|=24/25 := by
  rw [lowerSum_one, lowerSum_one]
  exact gcot_sharp_ordered_values

/-- An underestimated angle coefficient fails on the actual ordered spectra. -/
private theorem gcot_smaller_ordered_budget_rejected :
    ¬ |sourceOrderedEigenvalue (sourceLiftedCompression firstProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0-
      sourceOrderedEigenvalue (sourceLiftedCompression secondProjection sharpEffect 3)
        (sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0|≤12/25 := by
  rw [gcot_sharp_ordered_values]
  norm_num

/-- The empty trial range is accepted by the complete compression certificate. -/
private theorem gcot_zero_rank :
    SourceCompressedObservableTransport (0 : Operator 2 →ₗ[ℂ] Operator 2) 0
      zero_selfAdjoint zero_selfAdjoint 0 0 := by
  apply source_compressedObservable_transport
    (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 zero_selfAdjoint zero_selfAdjoint
    (fun _ => rfl) (fun _ => rfl) (by simp) (by simp) le_rfl (by norm_num)
  intro X
  simp [hsInner]

/-- A literal consumer retains every input of the sharp ordered theorem. -/
theorem gcot_ordered_literal
    {D : ℕ} (P R A : Operator D →ₗ[ℂ] Operator D)
    (hP : SourceSelfAdjoint P) (hR : SourceSelfAdjoint R) (hA : SourceSelfAdjoint A)
    (hPP : ∀ X, P (P X)=P X) (hRR : ∀ X, R (R X)=R X)
    (hdim : Module.finrank ℂ (LinearMap.range P)=Module.finrank ℂ (LinearMap.range R))
    {ε a b κ : ℝ} (hε : 0≤ε) (hε1 : ε<1) (hab : a≤b)
    (hκ : b+(b-a)*ε<κ)
    (hclose : ∀ X, (hsInner (P X-R X) (P X-R X)).re≤ε^2*(hsInner X X).re)
    (hlower : ∀ X, a*(hsInner X X).re≤(hsInner X (A X)).re)
    (hupper : ∀ X, (hsInner X (A X)).re≤b*(hsInner X X).re)
    (k : Fin (Fintype.card (Fin D × Fin D)))
    (hk : k.val<Module.finrank ℂ (LinearMap.range P)) :
    |sourceOrderedEigenvalue (sourceLiftedCompression P A κ)
        (sourceLiftedCompression_selfAdjoint P A hP hA κ) k-
      sourceOrderedEigenvalue (sourceLiftedCompression R A κ)
        (sourceLiftedCompression_selfAdjoint R A hR hA κ) k|≤(b-a)*ε :=
  source_compressedObservable_ordered_transport P R A hP hR hA hPP hRR hdim
    hε hε1 hab hκ hclose hlower hupper k hk

/-- A literal count consumer retains both projection and observable inputs. -/
theorem gcot_count_literal
    {D : ℕ} (P R A : Operator D →ₗ[ℂ] Operator D)
    (hP : SourceSelfAdjoint P) (hR : SourceSelfAdjoint R) (hA : SourceSelfAdjoint A)
    (hPP : ∀ X, P (P X)=P X) (hRR : ∀ X, R (R X)=R X)
    {ε a b κ t : ℝ} (hε : 0≤ε) (hε1 : ε<1) (hab : a≤b)
    (ht : t+(b-a)*ε<κ)
    (hclose : ∀ X, (hsInner (P X-R X) (P X-R X)).re≤ε^2*(hsInner X X).re)
    (hlower : ∀ X, a*(hsInner X X).re≤(hsInner X (A X)).re)
    (hupper : ∀ X, (hsInner X (A X)).re≤b*(hsInner X X).re) :
    sourceCompressedCount P A hP hA κ t≤
      sourceCompressedCount R A hR hA κ (t+(b-a)*ε) :=
  source_compressedObservable_count_transport P R A hP hR hA hPP hRR
    hε hε1 hab ht hclose hlower hupper


end QatlasOpenQuestionTests
