/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovStability
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Compression
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.SpectralPerturb

/-!
# The exact imaginary-time filter separates Hermitian energy levels

For the QLanczos comparison of arXiv:1901.07653v3, p. 5, a nonzero
real step preserves all eigenspaces, including degenerate ones. This
identifies the full cyclic spaces independently of the limiting
statement for a fixed smaller Krylov degree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.FilterSpectrum

open Matrix
open scoped Matrix.Norms.L2Operator
open Pencil Trajectory EvenTable
open FilterScale (filterOp)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι} {m : ℕ}
open KrylovSpace KrylovStability Compression
open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual
open Qatlib.Papers.AnalogDigital96.MainResults (matrix_exp_mulVec_of_eigen)

variable {x : State ι} {t a : ℝ}

/-- An energy eigenstate acquires the corresponding positive real weight. -/
theorem forward (hx : hamCLM H x = (a : ℂ) • x) (t : ℝ) :
    hamCLM (filterOp H t) x = (Real.exp (-t*a) : ℂ) • x := by
  have hv : H *ᵥ ⇑x = (a : ℂ) • ⇑x := congrArg (fun v : State ι => ⇑v) hx
  have he : ((-t) • H) *ᵥ ⇑x = (↑(-t*a) : ℂ) • ⇑x := by
    rw [Matrix.smul_mulVec,hv,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul,
      RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_mul]
  have h := matrix_exp_mulVec_of_eigen _ _ _ he
  rw [← Complex.ofReal_exp] at h
  exact PiLp.ext fun i => congrFun h i

/-- A nonzero filter eigenstate is an eigenstate of H, because the real
exponential is injective on the Hermitian spectrum at nonzero time. -/
theorem backward (hH : H.IsHermitian) (ht : t ≠ 0) (hx : x ≠ 0) {μ : ℂ}
    (he : hamCLM (filterOp H t) x = μ • x) :
    ∃ r : ℝ, hamCLM H x = (r : ℂ) • x := by
  let hA := ham_symmetric hH
  let b := hA.eigenvectorBasis rfl
  let vals := hA.eigenvalues rfl
  have ha (i) : hamCLM H (b i) = (vals i : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
  have hf (i) : hamCLM (filterOp H t) (b i) = (Real.exp (-t*vals i) : ℂ) • b i :=
    forward (ha i) t
  obtain ⟨j,hj⟩ : ∃ j, b.repr x j ≠ 0 := by
    by_contra! h
    apply hx
    apply b.repr.injective
    rw [map_zero]
    exact PiLp.ext h
  have key (i) (hi : b.repr x i ≠ 0) : (Real.exp (-t*vals i) : ℂ) = μ := by
    have hr := action_repr b (hamCLM (filterOp H t)).toLinearMap
      (fun j => Real.exp (-t*vals j)) hf x i
    change b.repr (hamCLM (filterOp H t) x) i = _ at hr
    rw [he,map_smul] at hr
    exact mul_right_cancel₀ hi hr.symm
  refine ⟨vals j,b.repr.injective ?_⟩
  rw [map_smul]
  apply PiLp.ext
  intro i
  change b.repr ((hamCLM H).toLinearMap x) i = (vals j : ℂ) * b.repr x i
  rw [action_repr b (hamCLM H).toLinearMap vals ha]
  by_cases hi : b.repr x i = 0
  · rw [hi,mul_zero,mul_zero]
  have hs := Real.exp_injective (Complex.ofReal_inj.mp ((key i hi).trans (key j hj).symm))
  rw [mul_left_cancel₀ (neg_ne_zero.mpr ht) hs]

/-- An invariant subspace of the filter is already invariant under H.
The proof uses the orthonormal eigenvectors of the compressed filter. -/
theorem stable_backward (hH : H.IsHermitian) (ht : t ≠ 0)
    {S : Submodule ℂ (State ι)} (hS : Stable (filterOp H t) S) : Stable H S := by
  let hA := Compression.symmetric (hermitian hH t) S
  let b := hA.eigenvectorBasis rfl
  have hmem (i) : hamCLM H (b i) ∈ S := by
    have he : hamCLM (filterOp H t) (b i) = (hA.eigenvalues rfl i : ℂ) • (b i).val := by
      have hi := hA.apply_eigenvectorBasis rfl i
      have hp : S.starProjection (hamCLM (filterOp H t) (b i)) =
          (hA.eigenvalues rfl i : ℂ) • (b i).val := congrArg Subtype.val hi
      rw [Submodule.starProjection_eq_self_iff.mpr (hS _ (b i).property)] at hp
      exact hp
    obtain ⟨r,hr⟩ := backward hH ht (Submodule.coe_eq_zero.not.mpr (b.orthonormal.ne_zero i)) he
    rw [hr]
    exact S.smul_mem _ (b i).property
  intro y hy
  let z : S := ⟨y,hy⟩
  change hamCLM H (S.subtype z) ∈ S
  rw [← b.sum_repr z,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,map_smul]
  exact S.smul_mem _ (hmem i)

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.FilterSpectrum
