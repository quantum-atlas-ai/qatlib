/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Rephase
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral hypotheses of the search lemma

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- Check the norm restriction directly from any complete list of
orthonormal eigenvectors, with no simplicity requirement below the top. -/
theorem spectral_gap {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (i : ι) (E : ι → ℝ) (hh : H.IsHermitian)
    (hv : ∀ j, op H (e j) = (E j:ℂ) • e j)
    (hi : E i = 1) (hc : 0 ≤ c) (hl : c < 1) (hb : ∀ j, j ≠ i → |E j| ≤ c) :
    Gap H (e i) c := by
  refine ⟨hh,e.orthonormal.norm_eq_one i,by rw [hv,hi,Complex.ofReal_one,one_smul],hc,hl,?_⟩
  intro x hx
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← e.sum_sq_norm_inner_right x,← e.sum_sq_norm_inner_right (op H x),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← test_hermitian hh,hv,inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,mul_pow]
  by_cases hj : j = i
  · rw [hj,hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hc).mpr (hb j hj))
    (sq_nonneg _)

/-- A second sufficient test using the norm distance to the top projector.
The eigenvector equation is still required to hold exactly. -/
theorem projector_gap (hh : H.IsHermitian) (hs : ‖s‖ = 1) (he : op H s = s)
    (hc : 0 ≤ c) (hl : c < 1) (hn : ‖op (H-target s)‖ ≤ c) :
    Gap H s c := by
  refine ⟨hh,hs,he,hc,hl,?_⟩
  intro x hx
  have hp := (op (H-target s)).le_of_opNorm_le hn x
  rwa [map_sub,_root_.sub_apply,apply_target,hx,zero_smul,sub_zero] at hp

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
