/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedImage
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Excluding an additional low-energy direction in the packed search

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

/-- A sufficient finite-size condition for isolating the two trial directions. -/
theorem large_root (hm : 0 < m) (hr : ρ m ≤ 1/16) :
    16 ≤ Real.sqrt m ∧ 16 ≤ (m:ℝ) := by
  have h := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (m:ℝ))
  rw [sqrt_rho hm] at h
  have hs : 16 ≤ Real.sqrt m := by linarith
  exact ⟨hs,by nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]⟩

/-- A narrow spectral interval prevents the marked adjacency output
of an orthogonal state from using the full degree. -/
theorem half_degree (hm : 0 < m) (hr : ρ m ≤ 1/16) (hv : v.1 ≠ i)
    (hz : amplitudeSum m x = 0)
    (he : ‖shifted (packed i v) γ x - (a:ℂ) • x‖ ≤ ρ m/8*‖x‖) :
    ‖op (oracle (packed i v)) (op (adjacency m) x)‖ ≤ (m:ℝ)/2*‖x‖ := by
  have hu := row_amplitude hm hv hz he
  have hs := (large_root hm hr).1
  have ha : 2*Real.sqrt m+2 ≤ (m:ℝ)/4 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]
  have hc : Real.sqrt m * (2*(m:ℝ)*(ρ m/8)+1) + (Real.sqrt m+2) ≤ (m:ℝ)/2 := by
    linear_combination ha + (m:ℝ)/4 * sqrt_rho hm
  refine (projected_image hv x).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)) le_rfl).trans ?_)
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-- If the projected adjacency is small, the marked component of a
low-energy state is bounded away from full norm. -/
theorem marked_bound (hg : 0 < γ) (hb : 16 ≤ (m:ℝ)*γ)
    (hy : ‖op (oracle F) (op (adjacency m) x)‖ ≤ (m:ℝ)/2*‖x‖)
    (he : ‖shifted F γ x‖ ≤ 1/8*‖x‖) :
    ‖op (oracle F) x‖ ≤ 3/4*‖x‖ := by
  have ht : (((m:ℝ)*γ:ℝ):ℂ) • op (oracle F) x =
      op (oracle F) (shifted F γ x) + op (oracle F) (op (oracle F) x) +
      (γ:ℂ) • op (oracle F) (op (adjacency m) x) := by
    rw [shifted_act,map_sub,map_sub,map_smul,map_smul,Complex.ofReal_mul,Complex.ofReal_natCast]
    module
  have hi := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((contract F _).trans he) ((contract F _).trans (contract F x))))
    (le_refl ‖(γ:ℂ) • op (oracle F) (op (adjacency m) x)‖))
  rw [← ht,real_norm,real_norm,abs_of_pos hg,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*γ)] at hi
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < (m:ℝ)*γ)).mp
  linarith only [hi,mul_le_mul_of_nonneg_left hy hg.le,
    mul_le_mul_of_nonneg_right hb (norm_nonneg x),norm_nonneg x]

/-- The only sum-zero state in the narrow interval is the zero vector. -/
theorem exclude_packed (hm : 0 < m) (hr : ρ m ≤ 1/16) (hv : v.1 ≠ i)
    (hg : 1 ≤ γ) (hz : amplitudeSum m x = 0) (ha : |a| ≤ ρ m)
    (he : ‖shifted (packed i v) γ x - (a:ℂ) • x‖ ≤ ρ m/8*‖x‖) : x = 0 := by
  have hp : 0 < γ := by linarith
  have hb : 16 ≤ (m:ℝ)*γ := (large_root hm hr).2.trans
    (le_mul_of_one_le_right (by positivity) hg)
  have hs : ‖shifted (packed i v) γ x‖ ≤ 1/8*‖x‖ := by
    refine (norm_le_norm_sub_add _ ((a:ℂ) • x)).trans ?_
    rw [real_norm]
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg x),
      mul_le_mul_of_nonneg_right hr (norm_nonneg x),norm_nonneg x]
  have ht := marked_bound hp hb (half_degree hm hr hv hz he) hs
  have hh : op (hopping m γ) x - ((-(m*γ):ℝ):ℂ) • x =
      shifted (packed i v) γ x + op (oracle (packed i v)) x := by
    rw [shifted_eq,generator,hopping,map_sub,_root_.sub_apply]
    module
  have hl := uniform_gap hm hp hz
  rw [hh] at hl
  have hi := hl.trans ((norm_add_le _ _).trans (add_le_add hs ht))
  exact norm_eq_zero.mp (by linarith [norm_nonneg x,mul_le_mul_of_nonneg_right hg (norm_nonneg x)])

end Qatlib.Papers.WongMultimark16.Search.Physical
