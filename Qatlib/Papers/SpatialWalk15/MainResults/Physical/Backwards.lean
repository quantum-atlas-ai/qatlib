/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LemmaTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of individual coordinates by a finite backward recursion

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Powers of a small operator applied to a unit vector. -/
theorem coordinate_power (hb : 0 ≤ b) (h : ∀ z, ‖op H z‖ ≤ b*‖z‖)
    (hv : ‖v‖ = 1) (m : ℕ) :
    ‖op (H^m) v‖ ≤ b^m := by
  induction m with
  | zero =>
    rw [pow_zero,map_one,pow_zero]
    exact hv.le
  | succ m ih =>
    rw [pow_succ',map_mul,pow_succ']
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hb)

/-- The eigenvector equation can be iterated at a single fixed coordinate
without losing a factor √n at every step. -/
theorem power_equation (he : (a:ℂ) • v = (t:ℂ) • s + op H v) (i : V) (m : ℕ) :
    (a:ℂ) * op (H^m) v i = (t:ℂ) * op (H^m) s i + op (H^(m+1)) v i := by
  have hf := congrArg (op (H^m)) he
  rw [map_smul,map_add,map_smul] at hf
  rw [pow_succ,map_mul]
  exact congrArg (fun z => z i) hf

/-- One step of the scalar recursion for the error budget. -/
theorem backward_scalar (hb : 0 ≤ b) (hl : b ≤ 1/4) (hs : 0 ≤ ε) (m r : ℕ) :
    b^m*ε + b^(m+1)*(4*ε+(2*b)^r) ≤ b^m*(4*ε+(2*b)^(r+1))/2 := by
  rw [pow_succ,pow_succ]
  have hu := mul_nonneg (mul_nonneg (pow_nonneg hb m) hs)
    (sub_nonneg.mpr hl)
  linarith

/-- For v solving a v = t s + H v, a controlled set of powers on s
upgrades a norm approximation to a relative estimate on each component.
The unused tail is bounded by the norm alone. -/
theorem backward_bound (hb : 0 ≤ b) (hl : b ≤ 1/4) (hs : 0 ≤ ε)
    (ha : 1/2 ≤ a) (ht : |t| ≤ 1) (hv : ‖v‖ = 1)
    (he : (a:ℂ) • v = (t:ℂ) • s + op H v) (hh : ∀ z, ‖op H z‖ ≤ b*‖z‖)
    (i : V) (h : ∀ m : ℕ, 0 < m → m ≤ k → ‖op (H^m) s i‖ ≤ b^m*ε)
    (hm : 0 < m) (hk : m+r ≤ k) :
    ‖op (H^m) v i‖ ≤ b^m*(4*ε+(2*b)^r) := by
  induction r generalizing m with
  | zero =>
    rw [pow_zero]
    exact ((PiLp.norm_apply_le _ i).trans (coordinate_power hb hh hv m)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  | succ r ih =>
    have h₁ := h m hm (by omega)
    have h₂ := ih (m := m+1) (by omega) (by omega)
    have hx := norm_add_le ((t:ℂ) * op (H^m) s i) (op (H^(m+1)) v i)
    rw [← power_equation he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a)] at hx
    have hu := (mul_le_of_le_one_left (norm_nonneg _) ht).trans h₁
    have hw := (hx.trans (add_le_add hu h₂)).trans (backward_scalar hb hl hs m r)
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (op (H^m) v i))]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
