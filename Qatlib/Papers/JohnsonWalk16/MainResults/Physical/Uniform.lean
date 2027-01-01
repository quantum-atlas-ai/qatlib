/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Model
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Input, measurement and the uniform energy

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k d : ℕ} {v w : JohnsonVertex n k} {t γ E β δ ε a b : ℝ}

/-- The initial amplitude of each physical vertex. -/
theorem start_at (w : JohnsonVertex n k) : start n k w = (ρ (n.choose k):ℂ) := rfl

/-- Agreement with the real state in the original layer-counting result. -/
theorem start_eq (w : JohnsonVertex n k) : start n k w = (uniformState n k w:ℂ) := by
  rw [uniformState,card_johnsonVertex]
  rfl

/-- The uniform input is a unit vector. -/
theorem start_norm (h : k ≤ n) : ‖start n k‖ = 1 := by
  have hp := Nat.choose_pos h
  have he : ‖start n k‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [start_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hp),
      Finset.sum_const,Finset.card_univ,card_johnsonVertex,nsmul_eq_mul]
    exact rho_square hp
  nlinarith only [he,norm_nonneg (start n k)]

/-- Success is a probability in the original vertex measurement. -/
theorem hit_bounds (h : k ≤ n) (w : JohnsonVertex n k) (γ t : ℝ) :
    hit w γ t ∈ Icc (0:ℝ) 1 := by
  have hb := (PiLp.norm_apply_le (walk (search w γ) t (start n k)) w).trans_eq
    ((walk_norm (hermitian w γ) t _).trans (start_norm h))
  refine ⟨sq_nonneg _,?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num)

/-- The adjacency has the actual uniform input as an eigenvector. -/
theorem regular (hn : 2*k ≤ n) :
    op (links n k) (start n k) = (valency n k:ℂ) • start n k := by
  ext v
  have h : start n k = profile v (fun _ => ρ (n.choose k)) := rfl
  rw [h,act,PiLp.smul_apply]
  have hr : radial v v (fun _ => ρ (n.choose k)) = valency n k * ρ (n.choose k) := by
    rw [← degree hn v v,radial,radial,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  rw [hr,Complex.ofReal_mul]
  rfl

/-- The shifted generator acts as rate times the graph Laplacian minus a single coordinate. -/
theorem action (w : JohnsonVertex n k) (γ : ℝ) (z : Vec n k) :
    op (shifted (search w γ) (refEnergy n k γ)) z =
      (γ:ℂ) • ((valency n k:ℂ) • z - op (links n k) z) - z w • ket w := by
  rw [laplacian,← mark_value]
  simp only [map_sub,map_smul,map_one]
  rfl

/-- Only the oracle contributes to the shifted uniform equation. -/
theorem start_action (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ : ℝ) :
    op (shifted (search w γ) (refEnergy n k γ)) (start n k) =
      -((ρ (n.choose k):ℂ) • ket w) := by
  rw [action,regular hn,sub_self,smul_zero,zero_sub,start_at]

/-- A ket extracts one coordinate by the usual complex inner product. -/
theorem ket_inner (w : JohnsonVertex n k) (u : Vec n k) : ⟪ket w,u⟫_ℂ = u w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp [ket_at,mul_ite]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
