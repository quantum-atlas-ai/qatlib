/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Tent
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stirling asymptotics for the mass at weight n/4

Taking the quotient of the three normalized factorials produces the
exact leading constant of the central binomial mass. Here n=4m and the
normalizing factor is the square root of m.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Real Coherent QuantumSpike Filter Stirling
open scoped Topology Nat

/-- Leading coefficient for √m times the resonant mass. -/
def central := √2 / (√3 * √π)

private def base (n : ℕ) := √(2 * (n:ℝ)) * ((n:ℝ)/Real.exp 1)^n

private theorem base_pos {n : ℕ} (h : 0 < n) : 0 < base n := by
  unfold base
  positivity

private theorem scaled_fact {n : ℕ} (h : 0 < n) : stirlingSeq n * base n = (n ! : ℝ) :=
  div_mul_cancel₀ _ (base_pos h).ne'

private theorem squares (m : ℕ) :
    √((m:ℝ)) * √3 * √(2 * ((4*m:ℕ):ℝ)) =
      √2 * √(2 * (m:ℝ)) * √(2 * ((3*m:ℕ):ℝ)) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * ((4*m:ℕ):ℝ)),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (m:ℝ)),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * ((3*m:ℕ):ℝ))]
  push_cast
  ring

private theorem powers (m : ℕ) :
    ((1/4:ℝ)^m * (1-1/4:ℝ)^(3*m)) * (((4*m:ℕ):ℝ)/Real.exp 1)^(4*m) =
      ((m:ℝ)/Real.exp 1)^m * (((3*m:ℕ):ℝ)/Real.exp 1)^(3*m) := by
  rw [show 4*m=m+3*m by omega,pow_add,mul_mul_mul_comm,← mul_pow,← mul_pow]
  push_cast
  congr 2 <;> ring

private theorem cancel (m : ℕ) :
    √((m:ℝ)) * √3 * atom m (1/4) * (m ! : ℝ) * ((3*m)! : ℝ) * base (4*m) =
      √2 * ((4*m)! : ℝ) * base m * base (3*m) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show m ≤ 4*m by omega)
  rw [show 4*m-m=3*m by omega] at hc
  have hf : (Nat.choose (4*m) m:ℝ)*(m ! : ℝ)*((3*m)! : ℝ) = ((4*m)! : ℝ) :=
    by exact_mod_cast hc
  rw [atom,mass,show 4*m-m=3*m by omega]
  unfold base
  calc
    _ = (√((m:ℝ)) * √3 * √(2 * ((4*m:ℕ):ℝ))) *
        ((Nat.choose (4*m) m:ℝ)*(m ! : ℝ)*((3*m)! : ℝ)) *
        (((1/4:ℝ)^m * (1-1/4:ℝ)^(3*m)) * (((4*m:ℕ):ℝ)/Real.exp 1)^(4*m)) := by ring
    _ = _ := by rw [squares,hf,powers];ring

/-- Quotient of the three exact Stirling sequences at finite m. -/
theorem quotient {m : ℕ} (hm : 0 < m) :
    √((m:ℝ)) * atom m (1/4) =
      √2 * stirlingSeq (4*m) / (√3 * stirlingSeq m * stirlingSeq (3*m)) := by
  have hs (n : ℕ) (hn : 0 < n) : 0 < stirlingSeq n := by
    have := Nat.factorial_pos n
    unfold stirlingSeq
    positivity
  have h3 : 0 < 3*m := by omega
  have h4 : 0 < 4*m := by omega
  rw [eq_div_iff (mul_pos (mul_pos (by positivity : 0 < √3) (hs _ hm)) (hs _ h3)).ne']
  apply mul_right_cancel₀ (mul_pos (mul_pos (base_pos hm) (base_pos h3)) (base_pos h4)).ne'
  calc
    _ = √((m:ℝ)) * √3 * atom m (1/4) * (stirlingSeq m * base m) *
        (stirlingSeq (3*m) * base (3*m)) * base (4*m) := by ring
    _ = _ := by rw [scaled_fact hm,scaled_fact h3,cancel,← scaled_fact h4];ring

/-- Limit of the binomial atom with the square-root normalization. -/
theorem atom_limit : Tendsto (fun m : ℕ => √((m:ℝ)) * atom m (1/4)) atTop (𝓝 central) := by
  have h := tendsto_stirlingSeq_sqrt_pi
  have h₃ := h.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 3*m by omega) tendsto_id)
  have h₄ := h.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 4*m by omega) tendsto_id)
  have ht := (h₄.const_mul √2).div ((h.const_mul √3).mul h₃) (by positivity)
  rw [show √2 * √π / (√3 * √π * √π) = central by
    unfold central;field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (quotient hm).symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
