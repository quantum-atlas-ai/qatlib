/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QDynamics10.MainResults.SmoothModel
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # The whole historical smooth-limit implication loses a prefactor

At positive n=M=d=UpsilonBar=duration=epsilon=1 and actual cost Q2,
every premise exponent is available but the conclusion bounds Q by1.
This refutes the original pointwise model, not source Corollary3's
asymptotic statement with uniform multiplicative constants.
-/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.Papers.QDynamics10.SmoothRows
open Qatlib.Papers.QDynamics10.MainResults.SmoothModel

/-- The complete old premise holds for the concrete positive-size cost-two instance. -/
theorem oldPremise : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ 1/(2*(k : ℝ)) ≤ δ ∧
    (2 : ℝ) ≤ ((1 : ℝ)*(logStar 1 : ℝ)+0)*1*(1 : ℝ)^2*
      (12*((5 : ℝ)/3)^(k-1)*(24*(k : ℝ)*(1 : ℝ)^2))*1*1*
        ((1 : ℝ)^2*1*1/1)^(1/(2*(k : ℝ))) := by
  intro δ hδ
  obtain ⟨k,hk,he⟩ := smallExponent δ hδ
  refine ⟨k,hk,he,?_⟩
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : (1 : ℝ) ≤ ((5 : ℝ)/3)^(k-1) := one_le_pow₀ (by norm_num)
  have hpk : (1 : ℝ) ≤ ((5 : ℝ)/3)^(k-1)*(k : ℝ) :=
    one_le_mul_of_one_le_of_one_le hp hk'
  norm_num [logStar] at ⊢
  nlinarith

/-- The actual old pointwise near-linear predicate fails on that same positive-size instance. -/
theorem oldConclusion : ¬NearLinear 2 1 0 1 1 1 1 1 := by
  intro h
  obtain ⟨k,_hk,_he,hb⟩ := h 1 (by norm_num)
  norm_num [logStar] at hb

/-- The entire original Corollary3 implication is false without the discarded prefactor or asymptotic constant. -/
theorem source3False : ¬(∀ (Q n nH M d : ℕ) (u dt e : ℝ),
    (∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ 1/(2*(k : ℝ)) ≤ δ ∧
      (Q : ℝ) ≤ ((n : ℝ)*(logStar n : ℝ)+(nH : ℝ))*(M : ℝ)*(d : ℝ)^2*
        (12*((5 : ℝ)/3)^(k-1)*(24*(k : ℝ)*(d : ℝ)^2))*u*dt*
          ((d : ℝ)^2*u*dt/e)^(1/(2*(k : ℝ)))) → NearLinear Q n nH M d u dt e) := by
  intro h
  apply oldConclusion
  apply h 2 1 0 1 1 1 1 1
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using oldPremise

end QatlibTests.Papers.QDynamics10.SmoothRows
