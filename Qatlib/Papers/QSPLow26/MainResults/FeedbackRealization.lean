/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary feedback and the oracle-compatible Gram identity

We use the Hilbert direct sum of a public space and a private space. A prescribed private response,
after the tagged query, enters the system matrix together with the public input. The system matrix
outputs the public transfer and returns the private response. This gives the mixed-evaluation
defect identity and its specialization to finitely many scalar-tagged unitary ports.

In finite dimension equality of the mixed Grams also constructs a single unitary system matrix for
the entire promise, as in [LowMQSP2026], Theorem 4.7. The realization concerns square public
transfers and supplied private responses. Analytic continuation, derivative identities, and circuit
synthesis are outside its scope. See [arXiv:2610.01125v1](https://arxiv.org/abs/2610.01125v1).
-/

open scoped InnerProductSpace BigOperators

namespace Qatlib.Papers.QSPLow26.MainResults

public section

variable {P L : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] {Ω : Type*}

/-- The steady-state equation for one system unitary, shared by every evaluation of the query. -/
@[expose] def RealizesFeedback (S : WithLp 2 (P × L) ≃ₗᵢ[ℂ] WithLp 2 (P × L))
    (Q : Ω → L →L[ℂ] L) (F : Ω → P →L[ℂ] P) (Γ : Ω → P →L[ℂ] L) : Prop :=
  ∀ ξ x, S (WithLp.toLp 2 (x, Q ξ (Γ ξ x))) = WithLp.toLp 2 (F ξ x, Γ ξ x)

/-- Unitary feedback preserves the mixed inner products before and after the query. The two
evaluations may use different oracle tuples, as in [LowMQSP2026], Equation (2.14). -/
theorem feedback_inner_defect {S : WithLp 2 (P × L) ≃ₗᵢ[ℂ] WithLp 2 (P × L)}
    {Q : Ω → L →L[ℂ] L} {F : Ω → P →L[ℂ] P} {Γ : Ω → P →L[ℂ] L}
    (h : RealizesFeedback S Q F Γ) (η ξ : Ω) (y x : P) :
    ⟪y, x⟫_ℂ - ⟪F η y, F ξ x⟫_ℂ =
      ⟪Γ η y, Γ ξ x⟫_ℂ - ⟪Q η (Γ η y), Q ξ (Γ ξ x)⟫_ℂ := by
  have hGram := S.inner_map_map (WithLp.toLp 2 (y, Q η (Γ η y)))
    (WithLp.toLp 2 (x, Q ξ (Γ ξ x)))
  rw [h η y, h ξ x] at hGram
  simp only [WithLp.prod_inner_apply] at hGram
  linear_combination -hGram

/-- A family of output columns with the same Gram as the input columns determines an isometry
on their span, which extends to a unitary on the ambient finite-dimensional space. -/
private theorem exists_unitary_of_gram {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (a b : I → V)
    (h : ∀ i j, ⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ) : ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (a i) = b i := by
  classical
  let A := Finsupp.linearCombination ℂ a
  let B := Finsupp.linearCombination ℂ b
  have hGram (s t : I →₀ ℂ) : ⟪A s, A t⟫_ℂ = ⟪B s, B t⟫_ℂ := by
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro s hs
    rw [LinearMap.mem_ker] at hs ⊢
    have hn := hGram s s
    rw [hs, inner_zero_left] at hn
    exact inner_self_eq_zero.mp hn.symm
  let T := ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hT (s : I →₀ ℂ) : T ⟨A s, LinearMap.mem_range_self A s⟩ = B s := by
    change (LinearMap.ker A).liftQ B hker (A.quotKerEquivRange.symm _) = B s
    rw [A.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply (LinearMap.ker A) B s
  let W : LinearMap.range A →ₗᵢ[ℂ] V := T.isometryOfInner (by
    rintro ⟨v, s, rfl⟩ ⟨w, t, rfl⟩
    change ⟪T ⟨A s, _⟩, T ⟨A t, _⟩⟫_ℂ = ⟪A s, A t⟫_ℂ
    rw [hT, hT, hGram])
  let U := LinearIsometryEquiv.ofSurjective W.extend
    (LinearMap.injective_iff_surjective.mp W.extend.injective)
  refine ⟨U, fun i => ?_⟩
  have hi : A (Finsupp.single i 1) = a i := by simp [A]
  rw [← hi]
  change W.extend (A (Finsupp.single i 1)) = b i
  rw [show W.extend (A (Finsupp.single i 1)) = W ⟨_, LinearMap.mem_range_self A _⟩
    from W.extend_apply ⟨_, LinearMap.mem_range_self A _⟩]
  change T ⟨_, LinearMap.mem_range_self A _⟩ = b i
  rw [hT]
  simp [B]

/-- The square-map part of [LowMQSP2026], Theorem 4.7: the mixed defect identity for the supplied
private responses is necessary and sufficient for one finite unitary feedback realization on the
given public and private spaces. The promise of evaluations may be infinite. -/
theorem exists_unitary_feedback_iff [FiniteDimensional ℂ P] [FiniteDimensional ℂ L]
    (Q : Ω → L →L[ℂ] L) (F : Ω → P →L[ℂ] P) (Γ : Ω → P →L[ℂ] L) :
    (∃ S, RealizesFeedback S Q F Γ) ↔
      ∀ η ξ y x, ⟪y, x⟫_ℂ - ⟪F η y, F ξ x⟫_ℂ =
        ⟪Γ η y, Γ ξ x⟫_ℂ - ⟪Q η (Γ η y), Q ξ (Γ ξ x)⟫_ℂ := by
  constructor
  · rintro ⟨S, h⟩
    exact feedback_inner_defect h
  · intro h
    let e := WithLp.linearEquiv 2 ℂ (P × L)
    have : FiniteDimensional ℂ (WithLp 2 (P × L)) :=
      FiniteDimensional.of_injective e.toLinearMap e.injective
    let a (p : Ω × P) : WithLp 2 (P × L) := WithLp.toLp 2 (p.2, Q p.1 (Γ p.1 p.2))
    let b (p : Ω × P) : WithLp 2 (P × L) := WithLp.toLp 2 (F p.1 p.2, Γ p.1 p.2)
    obtain ⟨S, hS⟩ := exists_unitary_of_gram a b (by
      intro ⟨η, y⟩ ⟨ξ, x⟩
      simp only [a, b, WithLp.prod_inner_apply]
      linear_combination h η ξ y x)
    exact ⟨S, fun ξ x => hS (ξ, x)⟩

/-- A contractive private query gives a transfer of spectral norm at most one. The bound is
uniform across evaluations on which the private queries are contractions. -/
theorem feedback_contractivity {S : WithLp 2 (P × L) ≃ₗᵢ[ℂ] WithLp 2 (P × L)}
    {Q : Ω → L →L[ℂ] L} {F : Ω → P →L[ℂ] P} {Γ : Ω → P →L[ℂ] L}
    (h : RealizesFeedback S Q F Γ) (ξ : Ω) (hQ : ‖Q ξ‖ ≤ 1) : ‖F ξ‖ ≤ 1 := by
  refine (F ξ).opNorm_le_bound zero_le_one fun x => ?_
  have hbalance := congrArg (fun v : WithLp 2 (P × L) => ‖v‖ ^ 2) (h ξ x)
  rw [S.norm_map, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hbalance
  change ‖x‖ ^ 2 + ‖Q ξ (Γ ξ x)‖ ^ 2 = ‖F ξ x‖ ^ 2 + ‖Γ ξ x‖ ^ 2 at hbalance
  have hle : ‖Q ξ (Γ ξ x)‖ ≤ ‖Γ ξ x‖ := by
    calc
      _ ≤ ‖Q ξ‖ * ‖Γ ξ x‖ := (Q ξ).le_opNorm _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hQ (norm_nonneg (Γ ξ x))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg (F ξ x)) (norm_nonneg x)]
  linarith

/-- At a norm-preserving query, the square finite-dimensional public transfer is itself unitary. -/
theorem feedback_boundary_unitary [FiniteDimensional ℂ P]
    {S : WithLp 2 (P × L) ≃ₗᵢ[ℂ] WithLp 2 (P × L)}
    {Q : Ω → L →L[ℂ] L} {F : Ω → P →L[ℂ] P} {Γ : Ω → P →L[ℂ] L}
    (h : RealizesFeedback S Q F Γ) (ξ : Ω) (hQ : ∀ v, ‖Q ξ v‖ = ‖v‖) :
    ∃ U : P ≃ₗᵢ[ℂ] P, ∀ x, U x = F ξ x := by
  let W : P →ₗᵢ[ℂ] P :=
    { toLinearMap := (F ξ).toLinearMap
      norm_map' := fun x => by
        have hbalance := congrArg (fun v : WithLp 2 (P × L) => ‖v‖ ^ 2) (h ξ x)
        rw [S.norm_map, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hbalance
        change ‖x‖ ^ 2 + ‖Q ξ (Γ ξ x)‖ ^ 2 = ‖F ξ x‖ ^ 2 + ‖Γ ξ x‖ ^ 2 at hbalance
        rw [hQ] at hbalance
        change ‖F ξ x‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg (F ξ x)) (norm_nonneg x)]
        linarith }
  exact ⟨LinearIsometryEquiv.ofSurjective W (LinearMap.injective_iff_surjective.mp W.injective),
    fun _ => rfl⟩

/-- For a fixed tuple of unitary ports, the mixed defect decomposes into scalar-tagged catalyst
kernels, as in [LowMQSP2026], Equation (2.11). The first evaluation's tag is conjugated. -/
theorem feedback_port_kernel {J : Type*} [Fintype J] {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    {S : WithLp 2 (P × PiLp 2 E) ≃ₗᵢ[ℂ] WithLp 2 (P × PiLp 2 E)}
    {Q : Ω → PiLp 2 E →L[ℂ] PiLp 2 E} {F : Ω → P →L[ℂ] P}
    {Γ : Ω → P →L[ℂ] PiLp 2 E} (h : RealizesFeedback S Q F Γ)
    (O : ∀ j, E j ≃ₗᵢ[ℂ] E j) (z : Ω → J → ℂ)
    (hQ : ∀ ξ v j, Q ξ v j = z ξ j • O j (v j)) (η ξ : Ω) (y x : P) :
    ⟪y, x⟫_ℂ - ⟪F η y, F ξ x⟫_ℂ =
      ∑ j, (1 - star (z η j) * z ξ j) * ⟪Γ η y j, Γ ξ x j⟫_ℂ := by
  rw [feedback_inner_defect h, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hQ, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map,
    starRingEnd_apply]
  ring

/-- If every evaluation lies in the closed polydisk and satisfies the feedback equation, the
public transfer has spectral norm at most one uniformly on the whole family of evaluations. -/
theorem feedback_polydisk_contractive {J : Type*} [Fintype J] {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    {S : WithLp 2 (P × PiLp 2 E) ≃ₗᵢ[ℂ] WithLp 2 (P × PiLp 2 E)}
    {Q : Ω → PiLp 2 E →L[ℂ] PiLp 2 E} {F : Ω → P →L[ℂ] P}
    {Γ : Ω → P →L[ℂ] PiLp 2 E} (h : RealizesFeedback S Q F Γ)
    (O : ∀ j, E j ≃ₗᵢ[ℂ] E j) (z : Ω → J → ℂ)
    (hQ : ∀ ξ v j, Q ξ v j = z ξ j • O j (v j)) (hz : ∀ ξ j, ‖z ξ j‖ ≤ 1) :
    ∀ ξ, ‖F ξ‖ ≤ 1 := by
  intro ξ
  apply feedback_contractivity h ξ
  refine (Q ξ).opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hQ, norm_smul, (O j).norm_map]
  have hj : ‖z ξ j‖ * ‖v j‖ ≤ ‖v j‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz ξ j) (norm_nonneg (v j))
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hj 2

end

end Qatlib.Papers.QSPLow26.MainResults
