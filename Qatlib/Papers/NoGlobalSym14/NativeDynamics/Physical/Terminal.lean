/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Trajectory
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical peak and a matching time lower bound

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

/-- The proposed stopping time as a function of the actual order. -/
def stop (n : ℕ) := Real.pi / 2 * Real.sqrt n

/-- The sign of the second phase is negative relative to the first. -/
theorem peak (hn : 0 < n) :
    stay (ρ n) (stop n) = 0 ∧ move (ρ n) (stop n) = Complex.I := by
  have he := phases 0 (show ρ n * stop n = Real.pi/2 from rho_clock hn)
  have hz : phase 0 (stop n) = 1 := by simp [phase]
  rw [hz,zero_sub,zero_add,one_mul] at he
  rw [move,stay,he.1,he.2]
  constructor <;> ring

/-- At the proposed time the entire state is close to a phase of the
marked ket. The identity uses the Laplacian Hamiltonian of Eq. (1). -/
theorem terminal (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) :
    ‖walk (generator G w γ) (stop n) (initial V) - Complex.I • ket w‖ ≤
      Real.pi/2*loss n k m γ + 2*ρ k := by
  have hn : 0 < n := by omega
  have ht : 0 ≤ stop n := by unfold stop; positivity
  have he := trajectory h hk hb hm w γ ht
  rw [(peak hn).1,(peak hn).2,zero_smul,zero_add,mul_comm (stop n),
    show ρ n * stop n = Real.pi/2 from rho_clock hn] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ?_)
  rw [← smul_sub,norm_smul,Complex.norm_I,one_mul]
  exact partner_close h hk hb hm w

/-- The failure probability is bounded by the square of the amplitude
error, for every mark of every nontrivial connected instance. -/
theorem failure_bound (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) :
    |success G w γ (stop n) - 1| ≤ (Real.pi/2*loss n k m γ + 2*ρ k)^2 := by
  have hu := (walk_norm (generator_hermitian h w γ) (stop n) (initial V)).trans
    (initial_norm h (by omega))
  rw [laplacian h]
  exact marked_failure w hu Complex.norm_I (terminal h hk hb hm w γ)

/-- Speed in the initial direction for the native shifted generator. -/
theorem speed (h : G.IsSRGWith n k l m) (hn : 0 < n) (w : V) (γ : ℝ) :
    ‖op (generator G w γ) (initial V)‖ = ρ n := by
  rw [initial_action h,norm_neg,norm_smul,ket_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (rho_pos hn)]

/-- Any fixed-in-time rate needs order √n evolution for a fixed
positive threshold. This includes the complete-graph boundary. -/
theorem lower_bound (h : G.IsSRGWith n k l m) (hn : 4 ≤ n)
    (w : V) (γ : ℝ) (ht : 0 ≤ t) (hp : 1/2 ≤ success G w γ t) :
    Real.sqrt n / 8 ≤ t := by
  have h₀ : 0 < n := by omega
  have hs : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hu := (walk_norm (generator_hermitian h w γ) t (initial V)).trans
    (initial_norm h h₀)
  have hd := drift (generator_hermitian h w γ) (initial V) ht
  rw [speed h h₀] at hd
  have he := probability w hu (show ‖initial V w‖ = ρ n by
    rw [initial_at h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos h₀)]) (rho_le h₀) hd
  have hi : (ρ n)^2 ≤ 1/4 := by rw [rho_sq];exact one_div_le_one_div_of_le (by norm_num) hs
  rw [laplacian h] at hp
  have hc : 1/8 ≤ t*ρ n := by linarith only [hp,hi,(abs_le.mp he).2]
  rw [ρ,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hc
  linarith

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
