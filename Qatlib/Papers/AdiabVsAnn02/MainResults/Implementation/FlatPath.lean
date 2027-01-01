/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatChain
public import Qatlib.Papers.AdiabVsAnn02.MainResults.EnergyScale
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict positivity along the original interpolation

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- Original driver scaling in Eq. (18), followed by the new integer costs. -/
def path (n : ℕ) (s : ℝ) := (1-s) • spinH0 n + s • problem n

/-- Hermiticity of the physical interpolation. -/
theorem physical (n : ℕ) (s : ℝ) : (path n s).IsHermitian :=
  ((spinH0_isHermitian n).smul (by simp [IsSelfAdjoint])).add
    ((self n).smul (by simp [IsSelfAdjoint]))

/-- Instantaneous ordered gap in the weight sector. -/
def split (n : ℕ) (s : ℝ) := lowTwoGapD (path n s) (physical n s)

/-- The minimum concerns the whole closed interpolation. -/
def minimum (n : ℕ) := sInf (split n '' Set.Icc (0:ℝ) 1)

/-- Entrywise continuity suffices for the ordered eigenvalue difference. -/
theorem regular (n : ℕ) : Continuous (split n) := by
  apply continuous_gap (physical n)
  intro i j
  simp only [path,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- All adjacent couplings persist until the terminal diagonal. -/
theorem split_pos (hn : 3 ≤ n) (hs : s ≤ 1) : 0 < split n s := by
  rcases hs.eq_or_lt with e|hs
  · subst s
    exact diagonal_positive (physical n 1) (by rw [Fintype.card_fin];omega)
      (fun i => cost n i.val) (by simp [path,problem]) 0 (sole (by omega))
  have h₁ : 0 < (1-s)*(Nat.choose (n-1) 2:ℝ) :=
    mul_pos (by linarith) (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1))
  have he (i j : Fin (n+1)) (h : i ≠ j) :
      path n s i j = (1-s)*(Nat.choose (n-1) 2:ℝ)*unitDriver n i j := by
    simp [path,problem,spinH0,h,mul_assoc]
  refine chain_positive (physical n s) (by omega) ?_ ?_
  · intro i j h
    rw [he i j h]
    exact mul_nonpos_of_nonneg_of_nonpos h₁.le (driver_off n i j h)
  intro i
  rw [he _ _ (by intro h;have := congrArg Fin.val h;simp at this)]
  exact mul_neg_of_pos_of_neg h₁ (driver_step i)

/-- Each finite problem has strictly positive minimum gap. -/
theorem minimum_pos (hn : 3 ≤ n) : 0 < minimum n := by
  obtain ⟨s,hs,h⟩ := attains (regular n)
  rw [minimum,← h]
  exact split_pos hn hs.2

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
