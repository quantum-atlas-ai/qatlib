/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ClockAccuracy
public import Qatlib.Papers.RepeatedLind23.MainResults.ClockWitness
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLabels

@[expose] public section

/-!
# An integer obstruction to a uniform reading of Theorem 5

Take order two, time π/2, one system term and two zero terms per bath.
Along this family the full right side of Eq. (56) decreases to zero.
Every sufficiently accurate exponential word contains a gate, even with
arbitrary normalized environment input. The test allows the number of
bath labels to grow and keeps the decomposition fixed per label.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- Source data realizing the two coefficient masses used in the test. -/
theorem clock_masses (m : ℕ) (τ : ℝ) :
    ∃ a v : Terms 2 1, a.op = clock.ham ∧ v.op = 0 ∧
      coefficientMass a.coeff = 1 ∧ interactionMass v = 0 ∧
      coefficientMass (weight m a v 0 τ) = 1 / m := by
  let a : Terms 2 1 := ⟨fun _ => 1,fun _ => pauliZ,fun _ => pauliZ_unitary⟩
  let v : Terms 2 1 := ⟨fun _ => 0,fun _ => pauliZ,fun _ => pauliZ_unitary⟩
  refine ⟨a,v,?_⟩
  rw [Signal.mass]
  simp [a,v,Terms.op,clock,coefficientMass,interactionMass]

/-- No uniform multiplicative constant bounds the physical gate count by
Eq. (56) on this family, even with the RI error under control. -/
theorem no_uniform_even_bound (C : ℝ) (d₀ : ℕ) :
    ∃ d : ℕ, d₀ < d ∧
      let m := labels d
      let t := Real.pi / 2
      let n := passes d
      let ε := 1 / (d : ℝ)
      correspondenceError clock (Thermal.baths (m := m) clock.ham (fun _ => 0) (fun _ => 0) t n)
        (fun _ => Thermal.state (1/2)) t n ≤ ε ∧
      ∀ (N : ℕ) (B : Operator N), B.trace = 1 →
        ∀ w : List (Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ),
        (lindbladSemigroup clock t CoherentBath.bath -
          riStepMap w.prod B CoherentBath.bath).traceNorm ≤ ε →
        C * evenDisplay 1 3 m n 1 0 0 t ε < w.length := by
  obtain ⟨d,h⟩ := exists_nat_gt (max (d₀ : ℝ) (C * (240 * (Real.pi/2) ^ (1 + 1/2 : ℝ))))
  have hd : d₀ < d := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) h)
  have hp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  refine ⟨d,hd,clock_accuracy hp,?_⟩
  intro N B hb w hw
  have he : 1 / (d : ℝ) < 2 :=
    lt_of_le_of_lt (div_le_self zero_le_one (by exact_mod_cast hp)) one_lt_two
  have hl : (1 : ℝ) ≤ w.length := by exact_mod_cast positive_length B hb w he hw
  refine lt_of_lt_of_le ?_ hl
  rw [even_display_free hp, ← mul_div_assoc, div_lt_one (by positivity)]
  exact lt_of_le_of_lt (le_max_right _ _) h

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
