/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.MotionTail
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Distance
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical cost interpolation and a state-dependent comparison

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

/-- The true trajectory from the uniform state at the constant delay T. -/
def driven (f : Reg n → ℝ) (T t : ℝ) : QState (Reg n) :=
  evolve (fun u => Hamming.path f (u/T)) (Uniform (Reg n)) t

/-- The actual register dynamics follows the original, unshifted Hamiltonian. -/
theorem equation (f : Reg n → ℝ) (T : ℝ) :
    Evolves (fun t => Hamming.path f (t/T)) (driven f T) T ∧
      driven f T 0 = Uniform (Reg n) := by
  exact ⟨evolve_solves (by unfold Hamming.path; fun_prop) _ _, evolve_zero _ _⟩

/-- Unitarity preserves total probability at each elapsed time. -/
theorem unit (f : Reg n → ℝ) (ht : t ∈ Icc (0:ℝ) T) : Normalized (driven f T t) := by
  obtain ⟨h,h0⟩ := equation f T
  exact h.normalized (fun _ _ => Crossing.hermitian _ _) (by
    rw [h0]; exact normalized_uniform Fintype.card_pos) ht

/-- The reference trajectory is the tensor evolution with an identical driver and clock. -/
theorem reference (n : ℕ) (T : ℝ) :
    driven (weightPot (n := n)) T = IndependentRegister.run n T := by
  have h : (fun t => Hamming.path (weightPot (n := n)) (t/T)) =
      (fun t => IndependentRegister.ham n (t/T)) := by
    funext t
    rw [← show IndependentRegister.cost (n := n) = weightPot from funext Hamming.cost_eq,
      Hamming.original]
  unfold driven IndependentRegister.run
  rw [h]

/-- Every component of the physical diagonal error. -/
theorem component (f : Reg n → ℝ) (v : QState (Reg n)) (s : ℝ) (x : Reg n) :
    ((Hamming.path f s - Hamming.path weightPot s) *ᵥ v) x =
      (s : ℂ) * (↑(f x - weightPot x) : ℂ) * v x := by
  rw [Hamming.path, Hamming.path, add_sub_add_left_eq_sub, ← smul_sub, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, costHamiltonian, costHamiltonian, sub_mulVec, Pi.sub_apply,
    mulVec_diagonal, mulVec_diagonal, ← sub_mul, Complex.ofReal_sub, mul_assoc]

/-- Bound the separation of the two final states by the error charged along
the independent reference path. -/
theorem displacement (f : Reg n → ℝ) (ht : 0 < T) (hd : 0 ≤ d)
    (hc : ∀ t ∈ Ioo (0:ℝ) T,
      Real.sqrt (nrmSq ((Hamming.path f (t/T) - Hamming.path weightPot (t/T)) *ᵥ
        IndependentRegister.run n T t)) ≤ d) :
    Real.sqrt (nrmSq (driven f T T - IndependentRegister.run n T T)) ≤ T*d := by
  obtain ⟨h,h0⟩ := equation f T
  obtain ⟨g,g0⟩ := equation (weightPot (n := n)) T
  rw [reference] at g g0
  have hq := compare h g le_rfl le_rfl ht.le (fun _ _ => Crossing.hermitian _ _)
    (fun _ _ => Crossing.hermitian _ _) hd hc
  simpa only [h0, g0, sub_self, nrmSq, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, Real.sqrt_zero, zero_add, sub_zero] using hq

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
