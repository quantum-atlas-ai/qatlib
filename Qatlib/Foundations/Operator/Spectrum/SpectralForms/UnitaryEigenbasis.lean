/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Eigenbases for finite-dimensional unitary operators

The declaration namespace is preserved for existing imports.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QWalkSearch02.MainResults

open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A linear isometry equivalence of a positive-dimensional complex inner product space has a
unit eigenvector with a unit-modulus eigenvalue. -/
theorem exists_unit_eigenvector (U : E ≃ₗᵢ[ℂ] E) (h : 0 < Module.finrank ℂ E) :
    ∃ (v : E) (μ : ℂ), ‖v‖ = 1 ∧ U v = μ • v ∧ ‖μ‖ = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (U : E →ₗ[ℂ] E)
  obtain ⟨v, hvmem, hvne⟩ := hμ.exists_hasEigenvector
  have hveq : U v = μ • v := by
    have h := Module.End.HasEigenvector.apply_eq_smul (f := (U : E →ₗ[ℂ] E)) ⟨hvmem, hvne⟩
    simpa using h
  have hvpos : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨((((‖v‖)⁻¹ : ℝ)) : ℂ) • v, μ, ?_, ?_, ?_⟩
  · have h1 : ‖(((‖v‖)⁻¹ : ℝ) : ℂ)‖ = (‖v‖)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    rw [norm_smul, h1, inv_mul_cancel₀ (ne_of_gt hvpos)]
  · rw [map_smul, hveq, smul_comm]
  · set c : ℂ := (((‖v‖)⁻¹ : ℝ) : ℂ) with hc
    have h1 : ‖c‖ = (‖v‖)⁻¹ := by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    have hiso : ‖U (c • v)‖ = ‖c • v‖ := U.norm_map _
    rw [map_smul, hveq, norm_smul, norm_smul, h1] at hiso
    have hvpos' : ‖v‖ ≠ 0 := ne_of_gt hvpos
    rw [norm_smul, h1, inv_mul_cancel₀ hvpos'] at hiso
    rw [show ‖v‖⁻¹ * (‖μ‖ * ‖v‖) = ‖μ‖ * (‖v‖⁻¹ * ‖v‖) by ring,
      inv_mul_cancel₀ hvpos', mul_one] at hiso
    exact hiso

omit [FiniteDimensional ℂ E] in

/-- A linear isometry equivalence preserves the orthogonal complement of an eigenvector whose
eigenvalue has modulus one. -/
lemma maps_orthogonal_eigenvector (U : E ≃ₗᵢ[ℂ] E) {v : E} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hv : U v = μ • v) {w : E} (hw : ⟪v, w⟫_ℂ = 0) : ⟪v, U w⟫_ℂ = 0 := by
  have hμ0 : μ ≠ 0 := by
    intro hc; rw [hc, norm_zero] at hμ; exact zero_ne_one hμ
  have hinner : ⟪v, U w⟫_ℂ = ⟪U.symm v, w⟫_ℂ := by
    conv_lhs => rw [← LinearIsometryEquiv.apply_symm_apply U v]
    rw [LinearIsometryEquiv.inner_map_map]
  have hsymm : U.symm v = μ⁻¹ • v := by
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hv, smul_smul,
      inv_mul_cancel₀ hμ0, one_smul]
  rw [hinner, hsymm, inner_smul_left, hw, mul_zero]

/-- A linear isometry equivalence on a complex inner product space of dimension `n` has an
orthonormal eigenbasis indexed by `Fin n`, with unit-modulus eigenvalues. See
[ShenviKempeWhaley2003]. -/
theorem exists_orthonormalBasis_eigenvector (n : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (U : E ≃ₗᵢ[ℂ] E), Module.finrank ℂ E = n →
      ∃ (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℂ),
        (∀ i, U (b i) = μ i • b i) ∧ (∀ i, ‖μ i‖ = 1) := by
  induction n with
  | zero =>
    intro E _ _ _ U hn
    refine ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hn), fun _ => 0, ?_, ?_⟩
    · intro i; exact i.elim0
    · intro i; exact i.elim0
  | succ n ih =>
    intro E _ _ _ U hn
    have : Fact (Module.finrank ℂ E = n + 1) := ⟨hn⟩
    have hpos : 0 < Module.finrank ℂ E := by rw [hn]; exact Nat.succ_pos n
    obtain ⟨v, μ0, hvnorm, hvU, hμnorm⟩ := exists_unit_eigenvector U hpos
    have hvne : v ≠ 0 := by
      intro hc; rw [hc, norm_zero] at hvnorm; exact zero_ne_one hvnorm
    have hWfin : Module.finrank ℂ ((ℂ ∙ v)ᗮ : Submodule ℂ E) = n :=
      Submodule.finrank_orthogonal_span_singleton hvne
    have hpres : ∀ x ∈ ((ℂ ∙ v)ᗮ : Submodule ℂ E), U x ∈ ((ℂ ∙ v)ᗮ : Submodule ℂ E) := by
      intro x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
      exact maps_orthogonal_eigenvector U hμnorm hvU hx
    set fr : ((ℂ ∙ v)ᗮ : Submodule ℂ E) →ₗ[ℂ] ((ℂ ∙ v)ᗮ : Submodule ℂ E) :=
      LinearMap.restrict (U : E →ₗ[ℂ] E) hpres with hfr
    have hfr_apply : ∀ x : ((ℂ ∙ v)ᗮ : Submodule ℂ E), (fr x : E) = U (x : E) := by
      intro x; rfl
    have hf_inj : Function.Injective fr := by
      intro a b hab
      apply Subtype.ext
      have h : (fr a : E) = (fr b : E) := congrArg Subtype.val hab
      rw [hfr_apply, hfr_apply] at h
      exact U.injective h
    have hf_norm : ∀ x : ((ℂ ∙ v)ᗮ : Submodule ℂ E), ‖fr x‖ = ‖x‖ := by
      intro x
      exact U.norm_map (x : E)
    have hf_surj : Function.Surjective fr := LinearMap.injective_iff_surjective.mp hf_inj
    let UW : ((ℂ ∙ v)ᗮ : Submodule ℂ E) ≃ₗᵢ[ℂ] ((ℂ ∙ v)ᗮ : Submodule ℂ E) :=
      LinearIsometryEquiv.ofSurjective (LinearIsometry.mk fr hf_norm) hf_surj
    have hUW_apply : ∀ x : ((ℂ ∙ v)ᗮ : Submodule ℂ E), (UW x : E) = U (x : E) := by
      intro x; exact hfr_apply x
    obtain ⟨bW, μW, hbW, hμW⟩ := ih ((ℂ ∙ v)ᗮ : Submodule ℂ E) UW hWfin
    set vf : Fin (n + 1) → E := Matrix.vecCons v (fun i => ((bW i : ((ℂ ∙ v)ᗮ : Submodule ℂ E)) : E)) with hvf
    have hon : Orthonormal ℂ vf := by
      rw [hvf, orthonormal_vecCons_iff]
      refine ⟨hvnorm, ?_, bW.orthonormal⟩
      intro i
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW i).2)
    have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ E := by simp [hn]
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range vf) := by
      have h := (basisOfOrthonormalOfCardEqFinrank hon hcard).span_eq
      have hcoe : (⇑(basisOfOrthonormalOfCardEqFinrank hon hcard) : Fin (n + 1) → E) = vf :=
        coe_basisOfOrthonormalOfCardEqFinrank hon hcard
      rw [← hcoe, h]
    refine ⟨OrthonormalBasis.mk hon hsp, Matrix.vecCons μ0 μW, ?_, ?_⟩
    · intro i
      rw [show (OrthonormalBasis.mk hon hsp : Fin (n + 1) → E) = vf from
        OrthonormalBasis.coe_mk hon hsp]
      refine Fin.cases ?_ ?_ i
      · rw [hvf, Matrix.cons_val_zero, Matrix.cons_val_zero]
        exact hvU
      · intro j
        rw [hvf, Matrix.cons_val_succ, Matrix.cons_val_succ, ← hUW_apply (bW j), hbW j]
        rfl
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hμnorm
      · intro j
        simpa using hμW j

end Qatlib.Papers.QWalkSearch02.MainResults
