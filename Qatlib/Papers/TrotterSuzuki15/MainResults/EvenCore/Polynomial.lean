/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Translates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial norm growth for all shifted Hamiltonian powers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


variable {F : ℝ → Packet}

/-- Multiplication by a position power preserves the polynomial
class of translates. -/
theorem Translates.power (h : Translates F) (n : ℕ) :
    Translates (fun a => (position^n) (F a)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact ih.multiply

/-- The shifted operator consists of the two multiplication
terms and minus the second spatial derivative. -/
theorem shifted_components (d : ℕ) (v : Packet) :
    shiftedOperator d v = v + (position^(2*d)) v - diff (diff v) := by
  ext x
  rw [shifted_eval,sub_eval,add_eval,position_power,potential,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,add_mul,one_mul]

/-- The shifted Hamiltonian preserves polynomial translates. -/
theorem Translates.shifted (h : Translates F) (d : ℕ) :
    Translates (fun a => shiftedOperator d (F a)) := by
  simp only [shifted_components]
  exact (h.add (h.power _)).sub h.differentiate.differentiate

/-- Each fixed power of the shifted Hamiltonian applied to
a translated probe stays in this polynomial class. -/
theorem probes_closed (d n : ℕ) :
    Translates (fun a => (shiftedOperator d ^ n) (probe a)) := by
  induction n with
  | zero =>
    simp only [pow_zero,Module.End.one_apply]
    exact .fixed (cutoff seed)
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact ih.shifted _

/-- Every polynomial translate has at most polynomial L²
growth in the absolute value of its center. -/
theorem Translates.bound (h : Translates F) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : ℝ, 2 ≤ |a| → ‖F a‖ ≤ C*|a|^n := by
  induction h with
  | fixed v =>
    exact ⟨0,‖v‖,norm_nonneg _,fun a _ => by rw [LinearIsometryEquiv.norm_map,pow_zero,mul_one]⟩
  | add _ _ ih jh =>
    obtain ⟨n,C,hC,h₁⟩ := ih
    obtain ⟨m,K,hK,h₂⟩ := jh
    refine ⟨max n m,C+K,by positivity,fun a ha => ?_⟩
    have ha₀ : 1 ≤ |a| := by linarith
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h₁ a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha₀ (le_max_left _ _)) hC))
      ((h₂ a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha₀ (le_max_right _ _)) hK)))
  | scale c _ ih =>
    obtain ⟨n,C,hC,h₁⟩ := ih
    refine ⟨n,‖c‖*C,by positivity,fun a ha => ?_⟩
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ a ha) (norm_nonneg _)
  | linear _ ih =>
    obtain ⟨n,C,hC,h₁⟩ := ih
    refine ⟨n+1,C,hC,fun a ha => ?_⟩
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (h₁ a ha) (abs_nonneg _)).trans_eq
      (by rw [pow_succ]; ring)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
