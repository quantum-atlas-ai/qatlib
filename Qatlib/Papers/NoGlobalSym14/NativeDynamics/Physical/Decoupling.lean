/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Law
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform decoupling of directions orthogonal to the initial and marked states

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

/-- A quantitative statement about the entire evolving state. The
error from replacing the corrected partner by the mark is uniform
in time because the exchange coefficient has modulus at most one. -/
theorem in_plane (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) {B : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ B * Real.sqrt n) :
    ‖walk (generator G w γ) t (initial V) -
      (stay (ρ n) t • initial V + move (ρ n) t • ket w)‖ ≤
      B*loss n k m γ + 2*ρ k := by
  have hn : 0 < n := by omega
  have hB : t*ρ n ≤ B := by
    rw [ρ,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hu
  have hm' : ‖move (ρ n) t‖ ≤ 1 := by
    rw [move,norm_div,Complex.norm_ofNat]
    have he := norm_sub_le (phase (-(ρ n)) t) (phase (ρ n) t)
    rw [phase_norm,phase_norm] at he
    linarith
  have hp := (trajectory h hk hb hm w γ ht).trans
    (mul_le_mul_of_nonneg_right hB (by unfold loss ρ; positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp ?_)
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hm').trans (partner_close h hk hb hm w)

/-- Any unit direction orthogonal to the two-dimensional search
subspace, including the third rotated basis vector, has small amplitude. -/
theorem decoupled (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) {x : EuclideanSpace ℂ V} (hx : ‖x‖ = 1)
    (hs : ⟪x,initial V⟫_ℂ = 0) (hw : ⟪x,ket w⟫_ℂ = 0) (γ : ℝ) {B : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ B * Real.sqrt n) :
    ‖⟪x,walk (hamiltonian G w γ) t (initial V)⟫_ℂ‖ ≤ B*loss n k m γ + 2*ρ k := by
  have hb' := in_plane h hk hb hm w γ ht hu
  have he := norm_inner_le_norm (𝕜:=ℂ) x
    (walk (generator G w γ) t (initial V) -
      (stay (ρ n) t • initial V + move (ρ n) t • ket w))
  rw [hx,one_mul,inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,hs,hw,
    mul_zero,mul_zero,add_zero,sub_zero] at he
  rw [shift_phase (hamiltonian G w γ) (-γ*k),shift h,inner_smul_right,
    norm_mul,phase_norm,one_mul]
  exact he.trans hb'

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
