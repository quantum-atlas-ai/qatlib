/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Tail
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Homogeneity and finite-section constraints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- Linear constraints continuous under coefficientwise convergence.
Every functional used below has finite support. -/
structure RowTest (H : (ℕ → ℝ) → ℝ) : Prop where
  /-- Ordinary linearity. -/
  linear : Constraint H
  /-- Continuity in the product topology expressed sequentially along ultrafilters. -/
  continuous : ∀ {U : Ultrafilter ℕ} {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ},
    Rows U F f → Tendsto (fun n => H (F n)) U (𝓝 (H f))

/-- Rescaling preserves a homogeneous restriction. -/
theorem Constraint.scale (h : Constraint H) (hf : H f = 0) (x : ℝ) : H (x • f) = 0 := by
  simpa [hf] using h x 0 f f

/-- Homogeneity of nodal norms. -/
theorem scale_mass (x : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    mass₁ n (x • f) = x^2*mass₁ n f := by
  simp only [mass₁,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

/-- Linear rescaling of the finite coordinate operator. -/
theorem op_scale (x : ℝ) (n : ℕ) (σ : ℝ) (f : ℕ → ℝ) :
    op n σ (x • f) = x • op n σ f := by
  funext i
  simp only [op,Pi.smul_apply,smul_eq_mul]
  ring

/-- The comparison sheet is quadratic in all input coefficients. -/
theorem Sheet.scale (A : Sheet) (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    A.form n (x • f) = x^2*A.form n f := by
  have hl : A.line n (x • f) = x • A.line n f := by
    funext i
    simp only [Sheet.line,op_scale,Pi.smul_apply,smul_eq_mul]
    ring
  have hq : A.square n (x • f) = x • A.square n f := by
    funext i
    simp only [Sheet.square,op_scale,Pi.smul_apply,smul_eq_mul]
    ring
  have hd : weighted n A.diag (x • f) = x^2*weighted n A.diag f := by
    rw [weighted,weighted,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm]
  rw [Sheet.form,Sheet.form,hd,hl,hq,scale_mass,scale_mass]
  ring

/-- Any violation of a proposed lower bound would yield a unit-norm
violation satisfying the same kernel constraint. -/
theorem Sheet.Valid.normalize (h : A.Valid) (ht : Constraint H)
    (hf : q = true → H f = 0) (he : A.form n f < E*mass₁ n f) :
    ∃ g, (q = true → H g = 0) ∧ mass₁ n g = 1 ∧ A.form n g < E := by
  have hp : 0 < mass₁ n f := by
    apply lt_of_le_of_ne (mass₁_nonneg n f)
    intro hz
    have hh := (h.floor n f).trans_lt he
    rw [← hz,mul_zero,mul_zero] at hh
    exact lt_irrefl _ hh
  let x := (√(mass₁ n f))⁻¹
  have hx : 0 < x := by unfold x;positivity
  have hh : x^2*mass₁ n f = 1 := by
    rw [show x = (√(mass₁ n f))⁻¹ from rfl,inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨x • f,fun hq => ht.scale (hf hq) _,(scale_mass _ _ _).trans hh,?_⟩
  rw [Sheet.scale]
  refine (mul_lt_mul_of_pos_left he (sq_pos_of_pos hx)).trans_eq ?_
  rw [mul_left_comm,hh,mul_one]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
