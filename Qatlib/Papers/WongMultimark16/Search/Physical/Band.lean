/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SpectralFilter
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residual bounds inside and outside a narrow spectral interval

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {μ ν η : ℝ} {S : Submodule ℂ (EuclideanSpace ℂ V)} {h : H.IsHermitian}


open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual


/-- Physical spectral support in an open interval with half-width η. -/
def InBand (h : H.IsHermitian) (μ η : ℝ) (x : EuclideanSpace ℂ V) :=
  ∀ i, η ≤ |h.eigenvalues i - μ| → h.eigenvectorBasis.repr x i = 0

/-- The residual is exactly the weighted squared distance in the full eigenbasis. -/
theorem energy_sum (h : H.IsHermitian) (x : EuclideanSpace ℂ V) (μ : ℝ) :
    ‖op H x - (μ:ℂ) • x‖^2 =
      ∑ i, (h.eigenvalues i-μ)^2 * ‖h.eigenvectorBasis.repr x i‖^2 :=
  residual_norm_sq h.eigenvectorBasis (op H).toLinearMap h.eigenvalues (basis_level h) x μ

/-- The residual norm of a vector supported in the interval. -/
theorem InBand.bound (hx : InBand h μ η x) (hp : 0 ≤ η) :
    ‖op H x - (μ:ℂ) • x‖ ≤ η*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [energy_sum h,mul_pow,← repr_norm_sum h.eigenvectorBasis x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : η ≤ |h.eigenvalues i-μ|
  · simp [hx i he]
  exact mul_le_mul_of_nonneg_right
    ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge he) 2))
    (sq_nonneg _)

/-- Applying the Hamiltonian does not enlarge the support. -/
theorem InBand.action (hx : InBand h μ η x) : InBand h μ η (op H x) := by
  intro i hi
  rw [action_at,hx i hi,mul_zero]

/-- Any linear difference stays in the interval. -/
theorem InBand.difference (hx : InBand h μ η x) (hy : InBand h μ η y) (z : ℂ) :
    InBand h μ η (x-z • y) := by
  intro i hi
  rw [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,hx i hi,hy i hi,smul_zero,sub_zero]

/-- When the free operator has no level near the interval, a vector on
which the oracle vanishes cannot have this spectral support. -/
theorem InBand.free (hx : InBand h μ η x) (hp : 0 < η)
    {A : Matrix V V ℂ} (ha : A.IsHermitian) (he : op H x = op A x)
    (hd : ∀ e, Level A e → η < |e-μ|) : x = 0 := by
  by_contra hn
  have ht := hx.bound hp.le
  rw [he] at ht
  obtain ⟨e,hl,hb⟩ := nearby_level ha (norm_pos_iff.mpr hn) hp.le ht
  exact (hd e hl).not_ge hb

end Qatlib.Papers.WongMultimark16.Search.Physical
