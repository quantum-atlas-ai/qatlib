/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Packing
public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Size

@[expose] public section

/-!
# The hard input is fixed before the workspace and the gate budget
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Wires evolution)

variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

/-- Largest integer strictly below the finite packing threshold. -/
def cutoff (n : ℕ) := (2^n-1)/(548+66*(n+1))

theorem below (n : ℕ) : (548+66*(n+1))*cutoff n < 2^n := by
  have h := Nat.mul_div_le (2^n-1) (548+66*(n+1))
  have hp := Nat.two_pow_pos n
  unfold cutoff
  omega

theorem maximal (hg : (548+66*(n+1))*g < 2^n) : g ≤ cutoff n := by
  rw [cutoff,Nat.le_div_iff_mul_le (by omega),mul_comm g]
  omega

/-- At every address length one input forces exponentially many
ordinary gates, even for the fixed tolerance 1/8. Any finite clean
ancilla type with final discard is allowed. -/
theorem hard (n : ℕ) :
    ∃ f : Table n, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Wires n) A g),
      finiteDiamondNorm ((realize u).map - evolution f) ≤ ENNReal.ofReal (1/8) →
        2^n ≤ (548+66*(n+1))*g := by
  let k := cutoff n
  have he : ∃ f : Table n, ∀ v : Program (Wires n) (Fin (2*k)) k,
      ¬ finiteDiamondNorm ((realize v).map - evolution f) ≤ ENNReal.ofReal (1/8) := by
    by_contra h
    push Not at h
    choose u hu using h
    exact (not_lt_of_ge (fixed u hu)) (below n)
  obtain ⟨f,hf⟩ := he
  refine ⟨f,?_⟩
  intro A _ _ g u h
  by_contra! hh
  obtain ⟨v,hv⟩ := canonical u (maximal hh)
  exact hf v (by rw [←hv]; exact h)

/-- One zero jump, a Hermitian energy, and linear Pauli row length.
Every term has the printed nonnegative weight and phase convention.
The specification norm is exponentially large. -/
theorem specification (f : Table n) :
    Fintype.card (Wires n) = n+2 ∧
    SpinPauli.Printed (SpinPauli.family f).energy (SignLogic.data (Wires n)) ∧
    (∀ i, SpinPauli.Printed ((SpinPauli.family f).jumps i) (SignLogic.data (Wires n))) ∧
    (∀ i, (SpinPauli.family f).spec.jump i = 0) ∧
    (2:ℝ)^n ≤ (SpinPauli.family f).scale := by
  obtain ⟨hh,hj⟩ := SpinPauli.format n (SpinFrequency.selector f)
  exact ⟨SpinPauli.wires _,hh,hj,SpinPauli.no_jump _ _,SpinPauli.scale_lower _ _⟩

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
