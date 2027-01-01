/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexGroups
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinguishing fidelity and state-norm error at the initial simplex approximation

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

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Uniform input versus the large residual cell g in the supplement. -/
theorem initial_projection (hm : 3 ≤ m) (u : Vertex m) :
    ⟪group u 6,start m⟫_ℂ =
      ((Real.sqrt (((m:ℝ)-1)*(m-2))*ρ (m*(m+1)):ℝ):ℂ) := by
  rw [Complex.ofReal_mul]
  exact overlap hm u 6 (start m) (fun _ _ => rfl)

/-- Missing probability on the other six colors. -/
theorem infidelity (hm : 3 ≤ m) (u : Vertex m) :
    1 - ‖⟪group u 6,start m⟫_ℂ‖^2 =
      (4*(m:ℝ)-2) / ((m:ℝ)*(m+1)) := by
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hx : 0 ≤ ((m:ℝ)-1)*(m-2) := mul_nonneg (by linarith) (by linarith)
  rw [initial_projection hm,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt hx,rho_sq,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- The omitted probability is of order 1/M. -/
theorem infidelity_bounds (hm : 3 ≤ m) (u : Vertex m) :
    (ρ m)^2 ≤ 1 - ‖⟪group u 6,start m⟫_ℂ‖^2 ∧
      1 - ‖⟪group u 6,start m⟫_ℂ‖^2 ≤ 4*(ρ m)^2 := by
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  rw [infidelity hm,rho_sq,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The norm error has order 1/√M. -/
theorem input_error (hm : 3 ≤ m) (u : Vertex m) :
    ρ m ≤ ‖group u 6-start m‖ ∧ ‖group u 6-start m‖ ≤ 3*ρ m := by
  have hp : 0 < m := by omega
  let q := Real.sqrt (((m:ℝ)-1)*(m-2))*ρ (m*(m+1))
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _) (rho_pos (by positivity)).le
  have he := norm_sub_sq (𝕜:=ℂ) (group u 6) (start m)
  rw [group_norm hm,start_norm hp,initial_projection hm,RCLike.re_to_complex,Complex.ofReal_re] at he
  obtain ⟨ha,hb⟩ := infidelity_bounds hm u
  rw [initial_projection hm,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ha hb
  change (ρ m)^2 ≤ 1-q^2 at ha
  change 1-q^2 ≤ 4*(ρ m)^2 at hb
  change ‖group u 6-start m‖^2 = 1^2-2*q+1^2 at he
  have h₁ : q ≤ 1 := by nlinarith [sq_nonneg (ρ m)]
  constructor
  · nlinarith [sq_nonneg (1-q),norm_nonneg (group u 6-start m)]
  · nlinarith [mul_nonneg hq (sub_nonneg.mpr h₁),rho_pos hp]

/-- Reading the O(1/√N) estimate as a uniform state-norm bound is
impossible. The lower bound times √N grows at least as fast as √(M+1). -/
theorem scaled_error (hm : 3 ≤ m) (u : Vertex m) :
    Real.sqrt ((m:ℝ)+1) ≤ Real.sqrt ((Fintype.card (Vertex m)):ℝ) * ‖group u 6-start m‖ := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.sqrt_mul hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (input_error hm u).1 (by positivity))
  rw [ρ,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]

/-- There is no size-independent constant making the norm bound valid
for every sufficiently large simplex. -/
theorem no_norm_rate (K : ℝ) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ 3 ≤ m ∧ ∃ u : Vertex m,
      K < Real.sqrt ((Fintype.card (Vertex m)):ℝ) * ‖group u 6-start m‖ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (K^2)
  let m := k+n+3
  have hm : 3 ≤ m := by unfold m; omega
  have hn : n ≤ m := by unfold m; omega
  have ht : 0 < Fintype.card (Vertex m) := by
    rw [card]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp ht
  refine ⟨m,hn,hm,u,lt_of_lt_of_le ?_ (scaled_error hm u)⟩
  have hx : (k:ℝ) ≤ m := by exact_mod_cast (show k ≤ m by unfold m; omega)
  nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ)+1 by positivity),Real.sqrt_nonneg ((m:ℝ)+1)]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
