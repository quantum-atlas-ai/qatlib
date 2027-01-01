/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Eigenstate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two actual overlap tests used on page four

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- Both measured overlaps have the claimed sign and size up to an
explicit norm bound. The initial one uses the whole starting state. -/
theorem overlaps (h : G.IsSRGWith n k l m) (hn : 0 < n) (hq : |q| = 1)
    {x : EuclideanSpace ℂ V} (hx : accurate G w n k m q s x) :
    ‖(Real.sqrt 2:ℂ)*x w + (q:ℂ)‖ ≤ radius n k + ρ n ∧
    ‖(Real.sqrt 2:ℂ)*⟪initial V,x⟫_ℂ - 1‖ ≤ radius n k + ρ n := by
  have hi := initial_norm h hn
  have hr : ‖(ρ n:ℂ)‖ = ρ n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hn)]
  have hs : ‖(q:ℂ)‖ = 1 := by rw [Complex.norm_real,Real.norm_eq_abs,hq]
  constructor
  · have he := (vertex_error _ _ w).trans hx.2.2.2
    rw [PiLp.smul_apply,PiLp.sub_apply,initial_at h,PiLp.smul_apply,ket_at,
      ite_eq_left rfl,smul_eq_mul,smul_eq_mul,mul_one] at he
    rw [show (Real.sqrt 2:ℂ)*x w + (q:ℂ) =
      ((Real.sqrt 2:ℂ)*x w-((ρ n:ℂ)-(q:ℂ))) + ρ n by ring]
    exact (norm_add_le _ _).trans (add_le_add he hr.le)
  have hu : ⟪initial V,ket w⟫_ℂ = (ρ n:ℂ) := by
    rw [← inner_conj_symm,read_at,initial_at h]
    simp
  have he := norm_inner_le_norm (𝕜:=ℂ) (initial V)
    ((Real.sqrt 2:ℂ) • x - (initial V - (q:ℂ) • ket w))
  rw [hi,one_mul,inner_sub_right,inner_smul_right,inner_sub_right,inner_smul_right,hu,
    inner_self_eq_norm_sq_to_K,hi] at he
  simp only [one_pow,RCLike.ofReal_one] at he
  rw [show (Real.sqrt 2:ℂ)*⟪initial V,x⟫_ℂ - 1 =
      ((Real.sqrt 2:ℂ)*⟪initial V,x⟫_ℂ - (1 - (q:ℂ)*ρ n)) - (q:ℂ)*ρ n by ring]
  refine (norm_sub_le _ _).trans (add_le_add (he.trans hx.2.2.2) ?_)
  rw [norm_mul,hr,hs,one_mul]

/-- The predicted negative and positive branches have different signs
and the gap has a uniform relative error estimate. -/
theorem gap (hn : 65536 ≤ n) {u v : EuclideanSpace ℂ V} {r : ℝ}
    (hu : accurate G w n k m (-1) r u) (hv : accurate G w n k m 1 s v) :
    ρ n*r < 0 ∧ 0 < ρ n*s ∧
    |(ρ n*s - ρ n*r)-2*ρ n| ≤ 112/(n:ℝ) := by
  obtain ⟨hp,hs,_⟩ := small_bounds hn
  have hl := abs_le.mp hu.2.2.1
  have hh := abs_le.mp hv.2.2.1
  refine ⟨mul_neg_of_pos_of_neg hp (by linarith),mul_pos hp (by linarith),?_⟩
  have hd : |s-r-2| ≤ 112*ρ n := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show ρ n*s-ρ n*r-2*ρ n = ρ n*(s-r-2) by ring,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hd hp.le).trans_eq ?_
  rw [show ρ n * (112*ρ n) = 112*(ρ n)^2 by ring,rho_sq]
  ring

/-- Hermiticity turns the two distinct energies into exact orthogonality. -/
theorem distinct (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n)
    {u v : EuclideanSpace ℂ V} {r : ℝ}
    (hu : accurate G w n k m (-1) r u) (hv : accurate G w n k m 1 s v) :
    ⟪u,v⟫_ℂ = 0 := by
  have hg := gap hn hu hv
  have ht : (driven G w n k m).IsHermitian := generator_hermitian h w _
  have he := test_hermitian ht v u
  rw [hu.2.1,hv.2.1,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  have hx := (hg.1.trans hg.2.1).ne
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun e => hx (Complex.ofReal_injective e))

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
