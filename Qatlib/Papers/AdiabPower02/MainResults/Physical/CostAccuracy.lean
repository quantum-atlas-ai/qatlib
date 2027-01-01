/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One cost precision for every sample and both Hamiltonians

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

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

/-- Inverse phase accuracy. The plus one handles even an empty cost word. -/
def resolution (b r : ℕ) (ε : ℝ) := ⌈16*π*b*r/ε⌉₊ + 1

/-- Precision for each of the two ordinary cost evaluators. -/
def tolerance (T ε : ℝ) := ε/(8*T)

/-- Local-gate budget for one phase, with both directions of the NAND pass. -/
def price (b c r : ℕ) (ε : ℝ) := 2*c+b*(9*resolution b r ε ^ 2)

/-- The same choice of fixed phase alphabet works for every wire and sample. -/
theorem rounding (b : ℕ) (hr : 0 < r) (he : 0 < ε) :
    b*(2*π/(resolution b r ε:ℝ)) ≤ ε/(8*r) := by
  have hp : 0 < (resolution b r ε:ℝ) := by unfold resolution; positivity
  have hb : 16*π*b*r/ε ≤ (resolution b r ε:ℝ) := by
    rw [resolution,Nat.cast_succ]
    exact (Nat.le_ceil _).trans (by linarith)
  rw [div_le_iff₀ he] at hb
  rw [← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  linarith

/-- Absolute cost error accumulates only for the time during which the term acts. -/
theorem arithmetic (ht : 0 < T) (hr : 0 < r) (he : 0 < ε)
    (hs : |s| ≤ T/r) : |s| * tolerance T ε ≤ ε/(8*r) := by
  refine (mul_le_mul_of_nonneg_right hs (by unfold tolerance; positivity)).trans ?_
  unfold tolerance
  apply le_of_eq
  field_simp

/-- The signed left and right coefficients are both bounded by one slice. -/
theorem durations (ht : 0 < T) (hk : k < r) :
    |leftTime T r k| ≤ T/r ∧ |rightTime T r k| ≤ T/r := by
  have hr := Nat.zero_lt_of_lt hk
  have hu : ((k+1:ℕ):ℝ)/r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have hl : 0 ≤ ((k+1:ℕ):ℝ)/r := by positivity
  rw [leftTime,rightTime,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)),
    abs_of_nonneg (mul_nonneg (by positivity) hl)]
  exact ⟨mul_le_of_le_one_right (by positivity) (by linarith),
    mul_le_of_le_one_right (by positivity) hu⟩

/-- Only an ordinary cost evaluator is needed. Sample times do not appear
in the classical input circuit or its output weights. -/
theorem compile_phase (hp : Evaluates p w f (tolerance T ε))
    (ht : 0 < T) (hr : 0 < r) (he : 0 < ε) (hs : |s| ≤ T/r) :
    Implements m (HamiltonianEvolution (costHamiltonian f) s)
      (price b p.program.length r ε) (ε/(4*r)) := by
  obtain ⟨z,hz⟩ := counts (show 0 < resolution b r ε by unfold resolution; omega) w s
  refine ⟨gadget p z,block p z,cost_gadget p z (fun i => (hz i).1),block_clean p z,
    block_unitary p z,hamiltonianEvolution_unitary (Gates.self _) _,?_⟩
  refine (bound hz hp).trans ?_
  exact (add_le_add (rounding b hr he) (arithmetic ht hr he hs)).trans_eq (by ring)

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
