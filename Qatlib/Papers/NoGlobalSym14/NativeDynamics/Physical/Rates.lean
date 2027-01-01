/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two rates and uniform errors at search scale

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

open ScalarModels

/-- Bound on the scaled deviation under the first prescription, from
the local restriction on the feasible SRG parameters. -/
theorem dense_loss (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    loss n k m (gammaC1 k) ≤ 2*ρ k + 4*Real.sqrt n / k := by
  have he := (offset_bound h hk hb hm).2
  unfold loss
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (he.2.trans he.1)
    (by positivity : 0 ≤ 2*Real.sqrt n)).trans_eq ?_)
  ring

/-- The second prescription works also for dense graphs. -/
theorem uniform_loss (hk : 0 < k) (hb : k+1 < n) (hm : 0 < m) :
    loss n k m (gammaC2 k n m) ≤ 2*ρ k + 4*ρ n := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hs : 0 < (n:ℝ) := by linarith
  rw [loss,second (by omega) hk hm,abs_of_pos (by positivity)]
  refine add_le_add le_rfl ?_
  unfold ρ
  field_simp
  rw [Real.sq_sqrt hs.le]
  linarith

/-- The entire success trajectory up to any fixed multiple B of √n. -/
theorem curve (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ : ℝ) {B e : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ B * Real.sqrt n) (he : loss n k m γ ≤ e) :
    |success G w γ t - Real.sin (t/Real.sqrt n)^2| ≤ 2*(B*e + ρ n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht' : t*ρ n ≤ B := by
    rw [ρ,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hu
  have hs : 0 ≤ t*ρ n := mul_nonneg ht (rho_pos (by omega)).le
  have hl : 0 ≤ loss n k m γ := by unfold loss ρ; positivity
  exact (sine h hk hb hm w γ ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul ht' he hl (hs.trans ht')) le_rfl) (by norm_num))

/-- A single bound for converting the rate-specific estimates to
failure probabilities at the physical stopping time. -/
theorem final_bound (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) {e : ℝ} (he : loss n k m γ ≤ e) :
    |success G w γ (stop n) - 1| ≤ (Real.pi/2*e + 2*ρ k)^2 := by
  refine (failure_bound h hk hb hm w γ).trans (pow_le_pow_left₀ ?_ ?_ 2)
  · unfold loss ρ
    positivity
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

/-- Equation (6) on the full physical walk. -/
theorem dense (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) :
    |success G w (gammaC1 k) (stop n) - 1| ≤
      (Real.pi/2*(2*ρ k+4*Real.sqrt n/k)+2*ρ k)^2 :=
  final_bound h hk hb hm w (dense_loss h hk hb hm)

/-- Equation (7) on the same walk, without a sparsity assumption. -/
theorem uniform (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) :
    |success G w (gammaC2 k n m) (stop n) - 1| ≤
      (Real.pi/2*(2*ρ k+4*ρ n)+2*ρ k)^2 :=
  final_bound h hk hb hm w (uniform_loss hk hb hm)

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
