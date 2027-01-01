/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A conserved residual for single-rate walks

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- The physical generator commutes with its own propagator. -/
theorem commute_walk (H : Matrix ι ι ℂ) (t : ℝ) (u : EuclideanSpace ℂ ι) :
    op H (walk H t u) = walk H t (op H u) := by
  have h : Commute H (HamiltonianEvolution H t) := by
    unfold HamiltonianEvolution
    exact ((Commute.refl H).smul_right _).exp_right
  have he := congrArg op h.eq
  rw [map_mul,map_mul] at he
  exact congrArg (fun A => A u) he

/-- The shifted energy error has constant norm for every time. -/
theorem conserved (hh : H.IsHermitian) (E t : ℝ) (u : EuclideanSpace ℂ ι) :
    ‖op (shifted H E) (walk H t u)‖ = ‖op (shifted H E) u‖ := by
  rw [shifted_eval,shifted_eval,commute_walk,← map_smul,← map_sub,walk_norm hh]

/-- Duality for Hermitian matrices in the physical state space. -/
theorem test_hermitian (hh : H.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    ⟪op H v,u⟫_ℂ = ⟪v,op H u⟫_ℂ := by
  have h : IsSelfAdjoint (op H) := by
    rw [IsSelfAdjoint,← map_star,hh.isSelfAdjoint]
  have he := ContinuousLinearMap.adjoint_inner_left (op H) u v
  rwa [h.adjoint_eq] at he

/-- Test a single output amplitude by a normalized vector whose shifted
energy residual approximates the marked basis vector. -/
theorem test_amplitude {z : ℂ} (hh : H.IsHermitian) (i : ι) (t : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : ‖op (shifted H E) u‖ ≤ a)
    (hb : ‖op (shifted H E) v-z • ket i‖ ≤ b) :
    ‖z‖ * ‖walk H t u i‖ ≤ a+b := by
  let K := shifted H E
  let ψ := walk H t u
  have hp : ‖ψ‖ = 1 := (walk_norm hh _ _).trans hu
  have hi : ⟪ket i,ψ⟫_ℂ = ψ i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp [ket_at,mul_ite]
  have h₀ : ‖⟪op K v,ψ⟫_ℂ‖ ≤ a := by
    rw [test_hermitian (shifted_hermitian hh E)]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hv,one_mul,show ‖op K ψ‖ = _ from conserved hh E t u]
    exact ha
  have h₁ := norm_inner_le_norm (𝕜:=ℂ) (op K v-z • ket i) ψ
  rw [hp,mul_one,inner_sub_left] at h₁
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub (0:ℂ) ⟪op K v,ψ⟫_ℂ ⟪z • ket i,ψ⟫_ℂ)
  rw [zero_sub,zero_sub,norm_neg,norm_neg] at h₂
  have hc := h₂.trans (add_le_add h₀ (h₁.trans hb))
  rwa [inner_smul_left,hi,norm_mul,RCLike.norm_conj] at hc

end Qatlib.Papers.Connectivity14.MainResults.Physical
