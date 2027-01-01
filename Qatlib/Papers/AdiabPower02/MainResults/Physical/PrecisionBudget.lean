/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CompiledWord
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing the binary precision and counting all fixed gates

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

/-- A positive integer at the requested inverse accuracy. -/
def level (r : ℕ) (ε : ℝ) := ⌈16*Real.pi*r/ε⌉₊ + 1

/-- Number of output bits. The comparison to the next power of two is
deliberately strict so this is defined even for small ratios. -/
def width (r : ℕ) (ε : ℝ) := (level r ε).log2 + 1

/-- The number of grid points grows at most linearly in r/ε. -/
theorem grid_size (r : ℕ) (he : 0 < ε) :
    16*Real.pi*r/ε ≤ (2:ℝ)^width r ε ∧
    (2:ℝ)^width r ε ≤ 2*(16*Real.pi*r/ε+2) := by
  have hl : level r ε ≤ 2^width r ε := Nat.lt_log2_self.le
  have hu : 2^width r ε ≤ 2*level r ε := by
    rw [width,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by unfold level; omega))
  have hc : 16*Real.pi*r/ε ≤ (level r ε:ℝ) := by
    rw [level,Nat.cast_succ]
    exact (Nat.le_ceil _).trans (by linarith)
  have hd : (level r ε:ℝ) ≤ 16*Real.pi*r/ε+2 := by
    rw [level,Nat.cast_succ]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*Real.pi*r/ε)]
  exact ⟨hc.trans (by exact_mod_cast hl),le_trans (by exact_mod_cast hu :
    (2:ℝ)^width r ε ≤ 2*(level r ε:ℝ)) (by linarith)⟩

/-- All 2r phase evaluations together consume at most half of the tolerance. -/
theorem accumulated (r : ℕ) (he : 0 < ε) :
    (r:ℝ)*(8*Real.pi/2^width r ε) ≤ ε/2 := by
  have h := (div_le_iff₀ he).mp (grid_size r he).1
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (2:ℝ)^width r ε)]
  linarith

/-- One finite-alphabet phase gate count is polynomial in the grid size. -/
theorem charge_le (b c : ℕ) :
    charge b c ≤ 2*c + 9*(2^b)^5 := by
  unfold charge scale
  have hh : b ≤ 2^b := Nat.lt_two_pow_self.le
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ 2^b*(9*(2^b*2^b)^2) := by gcongr
    _ = _ := by ring

/-- Elementary gates, charging every repeated rotation and every work-bit
assignment, bounded explicitly in terms of r, ε, and the NAND counts c,d. -/
theorem polynomial (n r c d : ℕ) (he : 0 < ε) :
    (count n r (width r ε) c d:ℝ) ≤
      r*(2*n+2*((c:ℝ)+d)+18*(2*(16*Real.pi*r/ε+2))^5) := by
  have h (k : ℕ) : (charge (width r ε) k:ℝ) ≤
      2*k+9*(2*(16*Real.pi*r/ε+2))^5 := by
    have hu : (charge (width r ε) k:ℝ) ≤ 2*k+9*((2:ℝ)^width r ε)^5 := by
      exact_mod_cast charge_le (width r ε) k
    have hp := (grid_size r he).2
    exact hu.trans (by gcongr)
  rw [count,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  push_cast
  linarith [h c,h d]

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
