/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Shift
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# State error for a quasimode with a specified energy

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- A residual of size ε on an arbitrary, possibly unnormalized
vector gives at most tε error relative to its predicted phase. -/
theorem approximate (hh : H.IsHermitian) (ht : 0 ≤ t)
    (he : ‖op H v - (E:ℂ) • v‖ ≤ ε) :
    ‖walk H t v - phase E t • v‖ ≤ t * ε := by
  rw [shift_phase H E t v, ← smul_sub, phase_action]
  have h := drift (shifted_hermitian hh E) v ht
  rw [shifted_eval] at h
  exact h.trans (mul_le_mul_of_nonneg_left he ht)

/-- Unitary evolution propagates an initial state error without
amplification. The other term is a separate endpoint estimate. -/
theorem propagate (hh : H.IsHermitian) (t : ℝ) (hi : ‖u - v‖ ≤ ε)
    (he : ‖walk H t v - w‖ ≤ d) : ‖walk H t u - w‖ ≤ ε + d := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (walk H t v) _).trans (add_le_add ?_ he)
  rwa [← map_sub,walk_norm hh]

/-- The two candidate energies differ by 2δ. At the chosen transfer
time, their relative phase is exactly minus one. -/
theorem phases (E : ℝ) (ht : δ*t = Real.pi/2) :
    phase (E-δ) t = phase E t * Complex.I ∧
    phase (E+δ) t = -(phase E t * Complex.I) := by
  have h : (δ:ℂ)*t = (Real.pi:ℂ)/2 := by exact_mod_cast ht
  have p : (-Complex.I*(t:ℂ))*((E-δ:ℝ):ℂ) =
      (-Complex.I*t)*E + (Real.pi:ℂ)/2*Complex.I := by
    rw [Complex.ofReal_sub,← h]
    ring
  have q : (-Complex.I*(t:ℂ))*((E+δ:ℝ):ℂ) =
      (-Complex.I*t)*E + -((Real.pi:ℂ)/2*Complex.I) := by
    rw [Complex.ofReal_add,← h]
    ring
  unfold phase
  rw [p,q,Complex.exp_add,Complex.exp_add,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  simp

end Qatlib.Papers.Connectivity14.MainResults.Physical
