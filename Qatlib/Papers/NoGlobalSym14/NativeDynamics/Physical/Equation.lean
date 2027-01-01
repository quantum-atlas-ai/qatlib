/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The graph Poisson equation without a spectral truncation

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E : ℝ}

/-- Exact shifted action on the neighbor-corrected vector at the
Poisson rate. All three cases in the proof are native graph coordinates. -/
theorem matched_action (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) :
    op (generator G w (matching n k m)) (partner G w n k m) =
      -((ρ n:ℂ) • initial V) := by
  obtain ⟨h₀,h₁,h₂⟩ := factors h hk hb hm
  rw [action h,partner_at,one_smul,partner,map_add,map_smul,adjacent,adjacent_twice h]
  ext v
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,
    ket_at,neighbors_at,initial_at h]
  have hr : (ρ n:ℂ) * (ρ n:ℂ) = ((1/(n:ℝ):ℝ):ℂ) := by
    rw [← pow_two,← Complex.ofReal_pow,rho_sq]
  rw [hr]
  by_cases hv : v = w
  · subst v
    simp [far]
    have e := congrArg Complex.ofReal h₀
    push_cast at e
    linear_combination e
  by_cases ha : G.Adj v w
  · simp [far,hv,ha]
    have e := congrArg Complex.ofReal h₁
    push_cast at e
    linear_combination e
  simp [far,hv,ha]
  have e := congrArg Complex.ofReal h₂
  push_cast at e
  linear_combination -e

/-- The residual at an arbitrary rate is the rate deviation multiplied
by the projection of the marked ket perpendicular to the input. -/
theorem partner_action (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) :
    op (generator G w γ) (partner G w n k m) + (ρ n:ℂ) • initial V =
      (deviation n k m γ:ℂ) • (ket w - (ρ n:ℂ) • initial V) := by
  have he := matched_action h hk hb hm w
  rw [action h,partner_at,one_smul] at he
  have hg : (matching n k m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (matching_pos (by omega) hk hm).ne'
  rw [action h,partner_at,one_smul,deviation,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div]
  let v := (k:ℂ) • partner G w n k m - op (G.adjMatrix ℂ) (partner G w n k m)
  have hv : (matching n k m:ℂ) • v = ket w - (ρ n:ℂ) • initial V := by
    rw [sub_eq_iff_eq_add] at he
    exact he.trans (neg_add_eq_sub _ _)
  calc
    _ = (γ:ℂ) • v - (ket w - (ρ n:ℂ) • initial V) := by unfold v; abel
    _ = _ := by
      rw [← hv,sub_smul,one_smul,smul_smul,div_mul_cancel₀ _ hg]

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
