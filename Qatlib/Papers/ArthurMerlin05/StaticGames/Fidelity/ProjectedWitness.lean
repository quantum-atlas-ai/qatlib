/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity.ProjectedMarginals
public import Mathlib.Analysis.Matrix.PosDef

/-!
# A supported verifier marginal for a projection outcome

[MarriottWatrous2005], Lemma 5.2, p. 18, uses the partial trace of a
trace-one joint state supported on the accepting subspace. For a positive
outcome probability, project the square-root purification of the input and
normalize that branch. When the probability vanishes, any state supported
on a nonzero accepting subspace suffices.
-/

@[expose] public section
set_option autoImplicit false
open scoped Matrix ComplexOrder MatrixOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric

namespace Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity

/-- Regard the message label as part of the purifying environment when only
the verifier's reduced state is retained. -/
private def moveMessage {D E : ℕ} {C : Type*} (X : Matrix (Fin D × Fin E) C ℂ) :
    Matrix (Fin D) (Fin E × C) ℂ := fun v p => X (v,p.1) p.2

/-- Moving the message into the environment traces it out of the row Gram matrix. -/
private theorem moved_gram {D E : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin D × Fin E) C ℂ) :
    moveMessage X * (moveMessage X)ᴴ = PartialTrace (X*Xᴴ) := by
  ext i j
  simp [moveMessage,PartialTrace,Matrix.mul_apply,Fintype.sum_prod_type]

/-- Moving the message index leaves the purification overlap unchanged. -/
private theorem moved_overlap {D E : ℕ} {C : Type*} [Fintype C]
    (X Y : Matrix (Fin D × Fin E) C ℂ) :
    ((moveMessage X)ᴴ * moveMessage Y).trace = (Xᴴ*Y).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    moveMessage,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- The overlap of rectangular amplitude matrices is bounded by the root
fidelity of their trace-one row Gram matrices in the original verifier basis. -/
private theorem amplitude_lower {D : ℕ} {C : Type*} [Fintype C]
    (hd : D ≤ Fintype.card C) (X Y : Matrix (Fin D) C ℂ)
    (hX : (X*Xᴴ).trace=1) (hY : (Y*Yᴴ).trace=1) :
    ‖(Xᴴ*Y).trace‖ ≤ Froot (X*Xᴴ) (Y*Yᴴ) := by
  classical
  let e := (Fintype.equivFin C).symm
  let A : Matrix (Fin D) (Fin (Fintype.card C)) ℂ := X.submatrix id e
  let B : Matrix (Fin D) (Fin (Fintype.card C)) ℂ := Y.submatrix id e
  have ha : A*Aᴴ=X*Xᴴ := by simp [A,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hb : B*Bᴴ=Y*Yᴴ := by simp [B,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hx := isPurification_of_amplitude_gram hX A ha
  have hy := isPurification_of_amplitude_gram hY B hb
  have h := purification_overlap_le_froot hd hx hy
  have hi : Qatlib.Foundations.PureStateMath.Inner (fun q : Fin D × Fin (Fintype.card C) => A q.1 q.2)
      (fun q => B q.1 q.2) = (Xᴴ*Y).trace := by
    simp only [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Pi.star_apply,Matrix.trace,
      Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,A,B,Matrix.submatrix_apply,
      id_eq,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Equiv.sum_comp e (fun c => ∑ i : Fin D, (starRingEnd ℂ) (X i c) * Y i c)
  rwa [hi] at h

/-- A nonnegative complex trace equals its real part as a complex scalar. -/
private theorem gram_real {I : Type*} [Fintype I] {J : Type*} [Fintype J]
    (X : Matrix I J ℂ) :
    (((X*Xᴴ).trace.re : ℝ) : ℂ) = (X*Xᴴ).trace := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg).2

/-- With a positive-probability outcome, the normalized projected purification
gives the supporting joint state and the squared-fidelity bound for its marginal. -/
theorem positive_outcome_supported {D E : ℕ} (hE : 0 < E)
    (P τ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) (hτ : τ.PosSemidef) (ht : τ.trace=1)
    (hp : 0 < (P*τ).trace.re) :
    ∃ ρ : Operator D, supportedMarginal P ρ ∧
      (P*τ).trace.re ≤ Froot (PartialTrace τ) ρ ^ 2 := by
  let X := CFC.sqrt τ
  let Z := P*X
  let p := (P*τ).trace.re
  let t := Real.sqrt p
  let Y := t⁻¹ • Z
  have htpos : 0 < t := Real.sqrt_pos.mpr hp
  have ht2 : t^2=p := Real.sq_sqrt hp.le
  have hxH : Xᴴ=X := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).1
  have hx : X*Xᴴ=τ := by rw [hxH]; exact CFC.sqrt_mul_sqrt_self τ hτ.nonneg
  have hza : Z*Zᴴ = P*τ*P := by
    dsimp [Z]; rw [Matrix.conjTranspose_mul,hP.eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc X, hx,← Matrix.mul_assoc]
  have hztr : (Z*Zᴴ).trace = (P*τ).trace := by
    rw [hza,Matrix.trace_mul_comm (P*τ) P,← Matrix.mul_assoc,hPP]
  have hpC : (p:ℂ) = (P*τ).trace := by simpa only [hztr] using gram_real Z
  have hscale : ((t⁻¹:ℝ):ℂ) * ((t⁻¹:ℝ):ℂ) * (p:ℂ) = 1 := by
    exact_mod_cast (show t⁻¹*t⁻¹*p=1 by rw [←ht2]; field_simp)
  have hy : (Y*Yᴴ).trace=1 := by
    dsimp [Y]
    simp only [Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,hztr,←hpC]
    simpa only [mul_assoc] using hscale
  have hfix : P*Y=Y := by dsimp [Y,Z]; rw [Matrix.mul_smul,←Matrix.mul_assoc,hPP]
  have hfix' : Yᴴ*P=Yᴴ := by simpa only [Matrix.conjTranspose_mul,hP.eq] using congrArg Matrix.conjTranspose hfix
  have hsupport : P*(Y*Yᴴ)*P=Y*Yᴴ := by rw [←Matrix.mul_assoc P,hfix,Matrix.mul_assoc,hfix']
  let ρ := PartialTrace (Y*Yᴴ)
  refine ⟨ρ,⟨Y*Yᴴ,Matrix.posSemidef_self_mul_conjTranspose _,hy,hsupport,rfl⟩,?_⟩
  have he : D ≤ Fintype.card (Fin E × (Fin D × Fin E)) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    calc D ≤ D*E := Nat.le_mul_of_pos_right _ hE
         _ ≤ E*(D*E) := Nat.le_mul_of_pos_left _ hE
  have h := amplitude_lower he (moveMessage X) (moveMessage Y)
    (by rw [moved_gram,hx,trace_partialTrace,ht]) (by rw [moved_gram,trace_partialTrace,hy])
  rw [moved_gram,moved_gram,hx,moved_overlap] at h
  have hov : (Xᴴ*Z).trace=(P*τ).trace := by
    dsimp [Z]; rw [Matrix.trace_mul_comm Xᴴ,Matrix.mul_assoc,hx]
  have hab : (Xᴴ*Y).trace = (t:ℂ) := by
    dsimp [Y]
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,hov,←hpC]
    exact_mod_cast (show t⁻¹*p=t by rw [←ht2]; field_simp)
  rw [hab,Complex.norm_real,Real.norm_of_nonneg htpos.le] at h
  change p ≤ Froot (PartialTrace τ) (PartialTrace (Y*Yᴴ)) ^ 2
  rw [←ht2]
  exact pow_le_pow_left₀ htpos.le h 2

/-- Every nonzero projection supports a trace-one joint state: divide it by
its strictly positive real trace and take the verifier marginal. -/
theorem nonzero_projection_supports {D E : ℕ} (P : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) (h0 : P≠0) :
    ∃ ρ, supportedMarginal P ρ := by
  have hps : P.PosSemidef := by
    simpa only [hP.eq,hPP] using Matrix.posSemidef_self_mul_conjTranspose P
  have htr : P.trace ≠ 0 := fun h => h0 (hps.trace_eq_zero_iff.mp h)
  have hreal : (P.trace.re : ℂ) = P.trace :=
    by
      apply Complex.ext
      · rfl
      · exact (Complex.nonneg_iff.mp hps.trace_nonneg).2
  have hpos : 0 < P.trace.re := lt_of_le_of_ne (Complex.nonneg_iff.mp hps.trace_nonneg).1
    (fun he => htr (by rw [←hreal,←he]; norm_num))
  let τ := P.trace.re⁻¹ • P
  have ht : τ.trace = 1 := by
    rw [show τ.trace = (P.trace.re⁻¹:ℝ) • P.trace from Matrix.trace_smul _ _,Complex.real_smul,←hreal]
    exact_mod_cast inv_mul_cancel₀ hpos.ne'
  exact ⟨_,τ,hps.smul (inv_nonneg.mpr hpos.le),ht,by
    dsimp [τ]; rw [Matrix.mul_smul,Matrix.smul_mul,hPP,hPP],rfl⟩

/-- The supported-state fidelity bound holds for every mixed input at every
nonzero output projection, including inputs of zero probability there. -/
theorem nonzero_outcome_supported {D E : ℕ} (hE : 0 < E)
    (P τ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) (h0 : P≠0) (hτ : τ.PosSemidef) (ht : τ.trace=1) :
    ∃ ρ : Operator D, supportedMarginal P ρ ∧
      (P*τ).trace.re ≤ Froot (PartialTrace τ) ρ ^ 2 := by
  by_cases hp : 0 < (P*τ).trace.re
  · exact positive_outcome_supported hE P τ hP hPP hτ ht hp
  · obtain ⟨ρ,hρ⟩ := nonzero_projection_supports P hP hPP h0
    exact ⟨ρ,hρ,(le_of_not_gt hp).trans (sq_nonneg _)⟩

end Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity
