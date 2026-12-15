/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Algebra.FiniteGroups.HiddenCosets.OracleFibers
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Orthogonal outputs of hidden-subgroup oracles

The state promises of [IvanyosMagniezSantha2003], Lemma 9 are modelled in complex
Euclidean space. Unit normalization and orthogonality give an orthonormal family
on the actual left-coset space and the exact uniform distance between different
outputs. A basis-state construction realizes the promises from classical hiding
labels. These results concern state vectors and their geometry. They do not
construct a coherent oracle circuit or a hidden-subgroup recovery algorithm.

See [the arXiv preprint](https://arxiv.org/abs/quant-ph/0102014v1).
-/

set_option autoImplicit false

namespace Qatlib.Foundations.FiniteGroups.HiddenCosets

open scoped InnerProductSpace

variable {G ι : Type*} [Group G] [Fintype ι]

/-- The outputs are unit vectors, constant on left cosets, and orthogonal across distinct cosets. -/
structure OrthogonalHiding (H : Subgroup G) (ψ : G → EuclideanSpace ℂ ι) : Prop where
  unit : ∀ x, ‖ψ x‖ = 1
  eq_of_mem : ∀ x y, x⁻¹ * y ∈ H → ψ x = ψ y
  orthogonal : ∀ x y, x⁻¹ * y ∉ H → ⟪ψ x, ψ y⟫_ℂ = 0

variable {H : Subgroup G} {ψ : G → EuclideanSpace ℂ ι}

/-- The output vectors have inner product one within each left coset. -/
theorem OrthogonalHiding.inner_eq_one (h : OrthogonalHiding H ψ) {x y : G}
    (hxy : x⁻¹ * y ∈ H) : ⟪ψ x, ψ y⟫_ℂ = 1 := by
  rw [← h.eq_of_mem x y hxy, inner_self_eq_norm_sq_to_K, h.unit x]
  norm_num

/-- Orthogonality and unit normalization make distinct cosets distinguishable by equality. -/
theorem OrthogonalHiding.hides (h : OrthogonalHiding H ψ) : Hides H ψ := by
  intro x y
  refine ⟨fun heq => ?_, h.eq_of_mem x y⟩
  by_contra hxy
  have hz := h.orthogonal x y hxy
  rw [← heq, inner_self_eq_norm_sq_to_K, h.unit x] at hz
  norm_num at hz

/-- Descending an orthogonal hiding oracle gives an orthonormal family indexed by left cosets. -/
theorem OrthogonalHiding.orthonormal_coset_embedding (h : OrthogonalHiding H ψ) :
    Orthonormal ℂ h.hides.cosetEmbedding := by
  constructor
  · intro a
    induction a using Quotient.inductionOn with
    | _ x => exact h.unit x
  · intro a b hne
    induction a, b using Quotient.inductionOn₂ with
    | _ x y => exact h.orthogonal x y (fun hxy => hne (QuotientGroup.eq.mpr hxy))

/-- All distinct cosets give outputs at the same Euclidean distance `√2`. -/
theorem OrthogonalHiding.norm_sub_eq_sqrt_two (h : OrthogonalHiding H ψ) {x y : G}
    (hxy : x⁻¹ * y ∉ H) : ‖ψ x - ψ y‖ = Real.sqrt 2 := by
  have hs : ‖ψ x - ψ y‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), h.unit x, h.unit y, h.orthogonal x y hxy]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg (ψ x - ψ y)), hs]

/-- A single positive threshold and a single pointwise error tolerance separate all cosets
under Euclidean perturbations of the oracle outputs. -/
theorem OrthogonalHiding.uniform_separation (h : OrthogonalHiding H ψ) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧ ∀ φ : G → EuclideanSpace ℂ ι,
      (∀ x, ‖φ x - ψ x‖ ≤ ε) →
      ∀ x y, ‖φ x - φ y‖ < t ↔ x⁻¹ * y ∈ H := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Real.sqrt 2 / 8, Real.sqrt 2 / 2, div_pos hpos (by norm_num),
    div_pos hpos (by norm_num), ?_⟩
  intro φ hφ x y
  constructor
  · intro hlt
    by_contra hxy
    have htri := dist_triangle4 (ψ x) (φ x) (φ y) (ψ y)
    simp only [dist_eq_norm] at htri
    rw [norm_sub_rev (ψ x) (φ x), h.norm_sub_eq_sqrt_two hxy] at htri
    linarith [hφ x, hφ y]
  · intro hxy
    have htri : ‖φ x - φ y‖ ≤ ‖φ x - ψ x‖ + ‖φ y - ψ y‖ := by
      calc
        _ ≤ ‖φ x - ψ x‖ + ‖ψ x - φ y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = _ := by rw [norm_sub_rev (ψ x) (φ y), h.eq_of_mem x y hxy]
    linarith [hφ x, hφ y]

/-- Encoding each label as a distinct standard basis vector realizes orthogonal hiding in the
Euclidean space indexed by the labels. -/
theorem Hides.orthogonal_basis_outputs {f : G → ι} (h : Hides H f) :
    OrthogonalHiding H (fun x => EuclideanSpace.basisFun ι ℂ (f x)) := by
  let b := EuclideanSpace.basisFun ι ℂ
  refine ⟨fun x => b.orthonormal.norm_eq_one (f x), ?_, ?_⟩
  · exact fun x y hxy => congrArg b ((h x y).mpr hxy)
  · exact fun x y hxy => b.orthonormal.inner_eq_zero (mt (h x y).mp hxy)

end Qatlib.Foundations.FiniteGroups.HiddenCosets
