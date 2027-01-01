/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Generator
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization scales of the active and marked uniform states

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

/-- Reciprocal amplitude cancels the square root of a positive count. -/
theorem sqrt_rho (hm : 0 < m) : Real.sqrt m * ρ m = 1 :=
  mul_inv_cancel₀ (by positivity)

/-- Scaling the inverse square root by M gives the ordinary root. -/
theorem size_rho (m : ℕ) : (m:ℝ)*ρ m = Real.sqrt m := by
  conv_lhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),sq]
  rw [mul_assoc,ρ]
  by_cases h : m = 0
  · simp [h]
  rw [mul_inv_cancel₀ (by positivity),mul_one]

/-- Separate the two square roots of a product. -/
theorem rho_product (m k : ℕ) : ρ (m*k) = ρ m * ρ k := by
  simp [ρ,Real.sqrt_mul,mul_comm]

/-- Exact rate of the final exchange in every active clique. -/
def lastCoupling (m k : ℕ) := Real.sqrt k * ρ m

/-- Stopping time of the second stage, or of a single stage if
all cliques are active. -/
def lastTime (m k : ℕ) := Real.pi / 2 * Real.sqrt m * ρ k

/-- The clock is set by the product of the marked fraction and the rate. -/
theorem last_clock (hm : 0 < m) (hk : 0 < k) :
    lastCoupling m k * lastTime m k = Real.pi/2 := by
  unfold lastCoupling lastTime
  rw [show Real.sqrt k * ρ m * (Real.pi/2 * Real.sqrt m * ρ k) =
    (ρ m * (Real.pi/2 * Real.sqrt m)) * (Real.sqrt k * ρ k) by ring,
    rho_clock hm,sqrt_rho hk,mul_one]

/-- A layout cannot mark more than a complete row. -/
theorem Layout.le (h : Layout R F k) (hp : 0 < R.card) : k ≤ m := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  have ht := Finset.card_filter_le (Finset.univ : Finset (Arm i))
    (fun j => (⟨i,j⟩ : Vertex m) ∈ F)
  simpa only [h i,ite_eq_left hi,Finset.card_univ,arms] using ht

/-- The coupling is a normalized overlap. -/
theorem lastCoupling_le (hm : 0 < m) (h : k ≤ m) : lastCoupling m k ≤ 1 := by
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast h))
    (rho_pos hm).le).trans_eq (sqrt_rho hm)

/-- The normalized row state consists of equally weighted cliques. -/
theorem uniform_rows (R : Finset (Label m)) :
    uniform (rows R) = ((ρ R.card * ρ m : ℝ):ℂ) • indicator (rows R) := by
  rw [uniform,rows_card,rho_product]

/-- The physical initial state is exactly the normalized union of all rows. -/
theorem all_rows (m : ℕ) : uniform (rows (Finset.univ : Finset (Label m))) = start m := by
  have he : rows (Finset.univ : Finset (Label m)) = Finset.univ := by
    ext v
    simp [in_rows]
  ext1 v
  simp [he,uniform,ind_at,mul_comm,start_at]

end Qatlib.Papers.WongMultimark16.Search.Physical
