/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact quartic equation in occupation coordinates

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- Coefficient of the harmonic square in position coordinates. -/
def trap := Hermite.slope width/2/width^2

/-- Linear coefficient after subtracting the translated trap. -/
def drift := 2*trap*pivot-Hermite.bias

/-- The harmonic part and the constant of the residual polynomial. -/
def base (i : ℕ) := number width i-trap*pivot^2

/-- The position powers in the residual after removing the constant term. -/
def remainder (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :=
  fourthPower • power n 4 f + (a-trap) • power n 2 f + drift • power n 1 f

/-- Occupation-coordinate Hamiltonian, also defined on zero extensions. -/
def act (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  base i*f i+remainder n a f i

/-- Exact polynomial including the constant due to translation. -/
theorem rest_eq (a x : ℝ) :
    rest a x = fourthPower*x^4+(a-trap)*x^2+drift*x-trap*pivot^2 := by
  rw [rest,quartic,drift,trap,div_pow]
  ring

/-- The matrix part involving neighboring sites is linear. -/
theorem remainder_combo (n : ℕ) (a x y : ℝ) (f g : ℕ → ℝ) :
    remainder n a (x • f+y • g) = x • remainder n a f+y • remainder n a g := by
  unfold remainder
  rw [power_combo,power_combo,power_combo]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- In the spatial spin, the residual is a multiplication operator. -/
theorem remainder_dual (h : Dual n f g) (a : ℝ) :
    Dual n (remainder n a f) (fun i => (rest a (site n i)+trap*pivot^2)*g i) := by
  have ht := ((power_dual h 4).combo (power_dual h 2) fourthPower (a-trap)).combo
    (power_dual h 1) 1 drift
  rw [one_smul,one_smul] at ht
  rw [remainder]
  convert ht using 1
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,rest_eq,times]
  ring

/-- Energy of a single occupation column. -/
theorem act_energy (h : Dual n f g) (a : ℝ) : dot n f (act n a f) = bench n a g := by
  have hh : dot n f (act n a f) =
      weighted n (number width) f + dot n f (remainder n a f)-trap*pivot^2*mass₁ n f := by
    simp only [dot,weighted,mass₁,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [act,base]
    ring
  rw [hh,← dot_dual h (remainder_dual h a),← h.mass,bench_eq h,add_sub_assoc]
  congr 1
  simp only [dot,mass₁,weighted,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The full occupation operator preserves the zero extension of the finite spin. -/
theorem short_act (hf : Short (n+1) f) (a : ℝ) : Short (n+1) (act n a f) := by
  intro i hi
  simp only [act,remainder,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hf i hi,
    short_power hf _ i hi,mul_zero,add_zero]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
