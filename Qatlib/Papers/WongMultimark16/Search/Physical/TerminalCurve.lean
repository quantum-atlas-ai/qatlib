/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.OrbitExchange
public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.WongMultimark16.Search.Physical.LastDetuned
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The evolution towards the marked superposition before the second deadline

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The full final interval, including any intermediate measurement time. -/
theorem Layout.terminal_path (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (ht : t ∈ Icc 0 (lastTime m k)) (γ : ℝ) :
    ‖walk (generator F γ) t (uniform (rows R)) -
      rotation (-(m*γ)) (lastCoupling m k) t (uniform (rows R)) (uniform F)‖ ≤
        lastError m k γ := by
  obtain ⟨hr,hb⟩ := row_norms hm hp
  obtain ⟨hf,hf'⟩ := h.mark_norms hk hp
  refine (rotation_bound (generator_hermitian F γ) ht.1 (ε := 2*|γ| + 2*|(m:ℝ)*γ-1|)
    ?_ ?_).trans ?_
  · rw [← shifted_eq,h.last_rows hk]
    exact (scaled_difference hr.le hb.le _).trans (le_add_of_nonneg_right (by positivity))
  · rw [← shifted_eq,h.last_marks hm]
    refine (norm_add_le _ _).trans (add_le_add (scaled_difference hf.le hf'.le _) ?_)
    refine scaled_difference hf.le ?_ _
    rw [norm_smul,hr,mul_one,Complex.norm_real,Real.norm_eq_abs,lastCoupling,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le)]
    exact lastCoupling_le hm (h.le hp)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (by positivity)

/-- Error in the marked amplitude throughout the final pulse on the
active-clique input. It also applies to the single-pulse distributed cases. -/
theorem Layout.terminal_read (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (ht : t ∈ Icc 0 (lastTime m k)) (γ : ℝ) :
    |‖op (oracle F) (walk (generator F γ) t (uniform (rows R)))‖ -
      (|Real.sin (lastCoupling m k*t)|)| ≤ lastError m k γ + lastCoupling m k := by
  have hz := rotation_read (contract F) (h.terminal_path hm hp hk ht γ)
  have hf := (h.mark_norms hk hp).1
  have hv : ‖op (oracle F) (uniform F)‖ = 1 := by
    rw [uniform] at hf ⊢
    rw [map_smul,included (show F ⊆ F from le_rfl),hf]
  rwa [hv,mul_one,h.projection hk,norm_smul,Complex.norm_real,Real.norm_eq_abs,hf,mul_one,
    abs_of_nonneg (by unfold lastCoupling; exact mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le :
      0 ≤ lastCoupling m k)] at hz

end Qatlib.Papers.WongMultimark16.Search.Physical
