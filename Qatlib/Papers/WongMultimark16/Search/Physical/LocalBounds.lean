/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Diagonal
public import Qatlib.Papers.WongMultimark16.Search.Physical.Scales
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of a localized state and its adjacency image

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

/-- Simultaneous bounds needed for the correction and its residual. -/
def LocalBound (x : Vec m) (b : ℝ) :=
  ‖x‖ ≤ b ∧ ‖op (adjacency m) x‖ ≤ 3*Real.sqrt m*b

/-- Real scaling of a complex vector. -/
theorem real_norm (a : ℝ) (x : Vec m) : ‖(a:ℂ) • x‖ = |a| * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]

/-- Componentwise monotonicity of the bound. -/
theorem LocalBound.mono (h : LocalBound x a) (ha : a ≤ b) : LocalBound x b :=
  ⟨h.1.trans ha,h.2.trans (mul_le_mul_of_nonneg_left ha (by positivity))⟩

/-- Subtract two corrections. -/
theorem LocalBound.sub (hx : LocalBound x a) (hy : LocalBound y b) :
    LocalBound (x-y) (a+b) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add hx.1 hy.1),?_⟩
  rw [map_sub,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add hx.2 hy.2)

/-- Scale a correction. -/
theorem LocalBound.scale (hx : LocalBound x a) (hc : |c| ≤ b) :
    LocalBound ((c:ℂ) • x) (b*a) := by
  have hb := (abs_nonneg _).trans hc
  constructor
  · rw [real_norm]
    exact mul_le_mul hc hx.1 (norm_nonneg _) hb
  · rw [map_smul,real_norm,mul_left_comm]
    exact mul_le_mul hc hx.2 (norm_nonneg _) hb

/-- Add a finite family of bounded corrections. -/
theorem LocalBound.sum {S : Finset (Vertex m)} {f : Vertex m → Vec m}
    (h : ∀ v ∈ S, LocalBound (f v) b) :
    LocalBound (∑ v ∈ S, f v) (S.card*b) := by
  constructor
  · have ht := Finset.sum_le_sum (fun v hv => (h v hv).1)
    rw [Finset.sum_const,nsmul_eq_mul] at ht
    exact (norm_sum_le _ _).trans ht
  · have ht := Finset.sum_le_sum (fun v hv => (h v hv).2)
    rw [Finset.sum_const,nsmul_eq_mul] at ht
    rw [map_sum,mul_left_comm (3*_)]
    exact (norm_sum_le _ _).trans ht

/-- One localized ket is spread over at most a square-root scale in norm. -/
theorem ket_bound (hm : 0 < m) (v : Vertex m) : LocalBound (ket v) 1 := by
  refine ⟨(ket_norm v).le,?_⟩
  rw [ket_action hm]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hm),size_rho,club_norm hm,ket_norm,ket_norm]
  linarith [Real.one_le_sqrt.mpr (show (1:ℝ) ≤ m by exact_mod_cast hm)]

/-- The inverse diagonal factors stay bounded on the first-stage range. -/
theorem inverse_bound (hb : 3/2 ≤ β) (F : Finset (Vertex m)) (v : Vertex m) :
    |inverseEntry F β v| ≤ 2 := by
  unfold inverseEntry markedWeight
  split
  · rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < β-1)),inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  · rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < β)),inv_le_iff_one_le_mul₀ (by linarith)]
    linarith

/-- The bound depends on the number of exceptional positions only. -/
theorem lifted_bound (hm : 0 < m) (hb : 3/2 ≤ β) (F S : Finset (Vertex m)) :
    LocalBound (lifted F β S) (S.card*2) := by
  apply LocalBound.sum
  intro v _
  simpa using (ket_bound hm v).scale (inverse_bound hb F v)

end Qatlib.Papers.WongMultimark16.Search.Physical
