/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Backwards
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Turning a norm approximation into a relative entry estimate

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

/-- The geometric tail is at most four times the initial amplitude
once the cutoff reaches the logarithm of the order. -/
theorem cutoff_tail (hn : 0 < n) (hk : 0 < depth n) (hb : 0 ≤ b) (hl : b ≤ 1/8) :
    (2*b)^(depth n - 1) ≤ 4*ρ n := by
  have hw : (2*b)^(depth n - 1) ≤ (1/4:ℝ)^(depth n - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine hw.trans ?_
  have hu : (n:ℝ) ≤ 4^depth n :=
    (order_depth hn).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hx : 1/(4^depth n:ℝ) ≤ ρ n := by
    rw [ρ,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]⟩).trans hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num))
  conv_rhs => rw [show depth n = depth n - 1 + 1 by omega,pow_succ]
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp)

/-- Relative estimate on Hv, using only tested powers of the input s. -/
theorem first_image (hn : 0 < n) (hk : 0 < depth n) (hb : 0 ≤ b) (hl : b ≤ 1/8)
    (ha : 1/2 ≤ a) (ht : |t| ≤ 1) (hv : ‖v‖ = 1)
    (he : (a:ℂ) • v = (t:ℂ) • s + op H v) (hh : ∀ z, ‖op H z‖ ≤ b*‖z‖)
    (i : V) (h : ∀ m : ℕ, 0 < m → m ≤ depth n → ‖op (H^m) s i‖ ≤ b^m*ρ n) :
    ‖op H v i‖ ≤ 8*b*ρ n := by
  have hu := backward_bound (r := depth n-1) hb (by linarith) (rho_pos hn).le
    ha ht hv he hh i h (by decide : 0 < 1) (by omega)
  rw [pow_one,pow_one] at hu
  linarith [mul_le_mul_of_nonneg_left (cutoff_tail hn hk hb hl) hb]

/-- Conversion from the image Hv to the pointwise difference v−s.
Both errors are measured relative to the amplitude of a single site. -/
theorem relative_error (i : V) (ha : 1/2 ≤ a) (hs : ‖s i‖ = ε)
    (he : (a:ℂ) • v = (t:ℂ) • s + op H v) (h : |a-t| ≤ 2*b)
    (hu : ‖op H v i‖ ≤ 8*b*ε) : ‖v i - s i‖ ≤ 20*b*ε := by
  have hp : 0 < a := by linarith
  have hs' : 0 ≤ ε := hs ▸ norm_nonneg _
  have he' : (a:ℂ) * (v i - s i) = ((t-a:ℝ):ℂ) * s i + op H v i := by
    have ho : (a:ℂ) * v i = (t:ℂ)*s i + op H v i := by
      exact congrArg (fun y : EuclideanSpace ℂ V => y i) he
    rw [Complex.ofReal_sub,mul_sub,ho]
    ring
  have ht := norm_add_le (((t-a:ℝ):ℂ) * s i) (op H v i)
  rw [← he',norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hp,abs_sub_comm t a,hs] at ht
  linarith [mul_le_mul_of_nonneg_right h hs',
    mul_le_mul_of_nonneg_right ha (norm_nonneg (v i - s i))]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
