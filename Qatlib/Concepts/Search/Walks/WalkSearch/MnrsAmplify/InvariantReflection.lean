/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.Lemma1Search

/-!
# Recursive amplification on an invariant subspace

In a finite-dimensional complex inner product space, an orthogonal marked subspace
specifies the phase flip. The effective reflection at each level fixes the previous iterate.
Its error is measured in the continuous-linear operator norm on a single invariant subspace.
The approximate amplification bound uses [MagniezNayakRolandSantha2011], Lemma 1.
The reflection and marking costs are inputs to the recursive ledger.
-/

@[expose] public section

namespace Qatlib.Concepts.WalkSearch.MnrsAmplify

open Qatlib.Concepts.WalkSearch.MnrsAmplify
open scoped Real

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The phase flip with eigenvalue minus one on the marked space and plus one on its
orthogonal complement. -/
noncomputable def markedFlip (M : Submodule ℂ W) : W ≃ₗᵢ[ℂ] W :=
  Mᗮ.reflection

/-- The phase flip negates every marked vector. -/
theorem marked_flip_apply_of_mem (M : Submodule ℂ W) {z : W} (hz : z ∈ M) :
    markedFlip M z = -z := by
  rw [markedFlip, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_mem_subspace_eq_self hz]

/-- The phase flip fixes every unmarked vector. -/
theorem marked_flip_apply_of_mem_orthogonal (M : Submodule ℂ W) {z : W} (hz : z ∈ Mᗮ) :
    markedFlip M z = z :=
  Submodule.reflection_mem_subspace_eq_self hz

/-- The difference between an effective reflection and the ideal line reflection, with domain
restricted to the invariant workspace. Its norm is the induced operator norm. -/
noncomputable def reflectionResidual (Rs : Submodule ℂ W) (u : W) (R : W ≃ₗᵢ[ℂ] W) :
    Rs →L[ℂ] W :=
  (R.toContinuousLinearEquiv.toContinuousLinearMap -
    (Submodule.span ℂ {u}).reflection.toContinuousLinearEquiv.toContinuousLinearMap).comp Rs.subtypeL

omit [FiniteDimensional ℂ W] in
/-- Evaluating the restricted operator gives the vector residual from the ideal line reflection. -/
theorem reflection_residual_apply (Rs : Submodule ℂ W) (u : W) (R : W ≃ₗᵢ[ℂ] W) (z : Rs) :
    reflectionResidual Rs u R z = R z + (z : W) - (2 : ℂ) • lineProj u z := by
  change R (z : W) - (Submodule.span ℂ {u}).reflection z = _
  rw [Submodule.reflection_apply, ← mnrs_line_projection_eq]
  simp only [two_smul]
  abel

omit [FiniteDimensional ℂ W] in
/-- A bound in the induced operator norm gives homogeneous error for each vector in the
workspace, including unnormalized vectors. -/
theorem reflection_error_le (Rs : Submodule ℂ W) (u : W) (R : W ≃ₗᵢ[ℂ] W)
    {β : ℝ} (hβ : ‖reflectionResidual Rs u R‖ ≤ β) {z : W} (hz : z ∈ Rs) :
    ‖R z + z - (2 : ℂ) • lineProj u z‖ ≤ β * ‖z‖ := by
  rw [← reflection_residual_apply Rs u R ⟨z, hz⟩]
  exact ((reflectionResidual Rs u R).le_opNorm ⟨z, hz⟩).trans
    (mul_le_mul_of_nonneg_right hβ (norm_nonneg z))

omit [FiniteDimensional ℂ W] in
/-- For a reflection that fixes the center, a homogeneous estimate on its orthogonal
complement also bounds the operator norm on the entire workspace. -/
theorem reflection_residual_le_of_orthogonal (Rs : Submodule ℂ W) (u : W)
    (R : W ≃ₗᵢ[ℂ] W) (hu : u ∈ Rs) (hfix : R u = u) {β : ℝ} (hβ : 0 ≤ β)
    (herr : ∀ z ∈ Rs, z ∈ (Submodule.span ℂ {u})ᗮ → ‖R z + z‖ ≤ β * ‖z‖) :
    ‖reflectionResidual Rs u R‖ ≤ β := by
  let L := Submodule.span ℂ {u}
  apply ContinuousLinearMap.opNorm_le_bound _ hβ
  intro z
  let p := L.starProjection (z : W)
  let q := Lᗮ.starProjection (z : W)
  have hp : p ∈ L := (L.orthogonalProjectionOnto (z : W)).property
  have hq : q ∈ Lᗮ := (Lᗮ.orthogonalProjectionOnto (z : W)).property
  have hsplit : p + q = (z : W) := L.starProjection_add_starProjection_orthogonal z
  have hpRs : p ∈ Rs := (Submodule.span_le.mpr (by simpa using hu)) hp
  have hqRs : q ∈ Rs := by
    rw [show q = (z : W) - p from L.starProjection_orthogonal_val z]
    exact Rs.sub_mem z.property hpRs
  have hRp : R p = p := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp
    rw [← ha, map_smul, hfix]
  have hLp : L.reflection p = p := Submodule.reflection_mem_subspace_eq_self hp
  have hLq : L.reflection q = -q := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hq
  change ‖R (z : W) - L.reflection (z : W)‖ ≤ β * ‖(z : W)‖
  rw [← hsplit, map_add, map_add, hRp, hLp, hLq, add_sub_add_left_eq_sub, sub_neg_eq_add, hsplit]
  exact (herr q hqRs hq).trans
    (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le Lᗮ z) hβ)

/-- A fixed workspace for recursive amplification through level `n`. Each layer preserves
the workspace, fixes the previous iterate and meets the scheduled operator-norm tolerance. -/
structure InvariantSchedule (M Rs : Submodule ℂ W) (x : W)
    (R : ℕ → W ≃ₗᵢ[ℂ] W) (γ : ℝ) (n : ℕ) : Prop where
  initial_mem : x ∈ Rs
  project_mem : ∀ z ∈ Rs, markProj M z ∈ Rs
  layer_mem : ∀ i, 1 ≤ i → i ≤ n → ∀ z ∈ Rs, R i z ∈ Rs
  fixes_previous : ∀ i, 1 ≤ i → i ≤ n →
    R i (raaState (markedFlip M) R x (i - 1)) = raaState (markedFlip M) R x (i - 1)
  residual_le : ∀ i, 1 ≤ i → i ≤ n →
    ‖reflectionResidual Rs (raaState (markedFlip M) R x (i - 1)) (R i)‖ ≤ betaAt γ i

/-- A level can be implemented using three copies of the previous iterate, one of them
inverted, together with the phase flip and the reflection conjugated back to the input frame.
This identity explains the recursive ledger when the reflection is priced in that frame and
inverse calls have the same cost as forward calls. -/
theorem raa_succ_conjugated (M : Submodule ℂ W) (R : ℕ → W ≃ₗᵢ[ℂ] W)
    (i : ℕ) (z : W) :
    let A := raaUnitary (markedFlip M) R i
    let B := (A.trans (R (i + 1))).trans A.symm
    raaUnitary (markedFlip M) R (i + 1) z =
      A (B (A.symm (markedFlip M (A z)))) := by
  simp [raaUnitary]

/-- At the first ideal-angle crossing window, the marked projection norm is at least
`1 / √2 - γ`, with the logarithmic reflection and marking costs charged recursively. -/
theorem approximate_raa (M Rs : Submodule ℂ W) (x : W) (hx : ‖x‖ = 1)
    (R : ℕ → W ≃ₗᵢ[ℂ] W) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (n : ℕ)
    (h : InvariantSchedule M Rs x R γ n)
    (costR : ℕ → ℝ) (costMark c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcost : ∀ i, 1 ≤ i → i ≤ n → costR i ≤ c₁ * Real.log (1 / betaAt γ i))
    (hmark : costMark ≤ c₂)
    (hwin : (3 : ℝ) ^ n * Real.arcsin (Real.sqrt (markedMass M x)) ∈
      Set.Icc (π / 4) (3 * π / 4))
    (hfirst : ∀ j < n, (3 : ℝ) ^ j * Real.arcsin (Real.sqrt (markedMass M x)) ∉
      Set.Icc (π / 4) (3 * π / 4)) :
    1 / Real.sqrt 2 - γ ≤ ‖markProj M (raaState (markedFlip M) R x n)‖ ∧
      raaCost costR costMark n ≤ 3 ^ n * (c₁ * (Real.log (1 / γ) + 3) + c₂) :=
  mnrs_approximate_raa_lemma_one W M (markedFlip M)
    (fun _ hz => marked_flip_apply_of_mem M hz)
    (fun _ hz => marked_flip_apply_of_mem_orthogonal M hz)
    x hx γ hγ hγ₁ n R c₁ c₂ hc₁ hc₂ costR costMark Rs
    h.initial_mem h.project_mem h.layer_mem h.fixes_previous
    (fun i hi hn _ hz _ => reflection_error_le Rs _ _ (h.residual_le i hi hn) hz)
    hcost hmark hwin hfirst

end Qatlib.Concepts.WalkSearch.MnrsAmplify
