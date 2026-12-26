/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedRotation
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.CountedPower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# A counted amplitude amplification experiment

Choose a basis state, a Boolean flag and a power before binding the preparation
oracle. The flag controls both the marking reflection and the final event.
The Born law covers success probabilities zero and one as well as the open
interval [BrassardEtAl2002]. One power step pays for two uses of the preparation
or its inverse, a seed reflection and a marking reflection.

## References

* [Brassard et al., 2002][BrassardEtAl2002]
-/

noncomputable section

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.ProgramKit Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.AmplitudeCore.CountedPower

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Measure the flagged event on the actual k-th power, for every unitary
preparation. The angle is inferred from the initial Born mass. -/
theorem born_probability {A : Matrix I I ℂ} (hA : A ∈ unitaryGroup I ℂ)
    (z : I) (S : Finset I) (k : ℕ) :
    let a := MeasureProb (preparedAAState A z) S
    MeasureProb (Run (preparedMark S) (preparedAACircuit A z k) (Ket z)) S =
      Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  intro a
  obtain ⟨_, _, _, _, h0, h1⟩ := prepared_aa_component_masses A z S hA
  rcases h0.eq_or_lt with h | h
  · rw [(prepared_aa_endpoint_states A z S k hA).1 h.symm]
    simp [a, ← h]
  rcases h1.eq_or_lt with e | e
  · have hw (φ : QState I) : MeasureProb (((-1 : ℂ) ^ k) • φ) S = MeasureProb φ S := by
      simp [MeasureProb, BornProb]
    rw [(prepared_aa_endpoint_states A z S k hA).2 e, hw, e,
      show a = 1 from e, Real.sqrt_one, Real.arcsin_one,
      show (2 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + k * Real.pi by ring,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_nat_mul_pi]
    simp only [one_mul, zero_mul, add_zero, ← pow_mul, mul_comm k 2]
    rw [pow_mul]
    norm_num
  have hs : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa [a] using e
  apply prepared_aa_born_success A z S _ k hA (Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h))
    (Real.arcsin_lt_pi_div_two.mpr hs)
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hs.le, Real.sq_sqrt h0]

/-- The seed and marking reflections are independent of the state preparation. -/
def event (z : I) (flag : I → Bool) (k : ℕ) : AdjointProgram I Bool :=
  shot (outerProduct_reflection_unitary (normalized_ket z))
    (prepared_aa_reflection_and_access 1 z (Finset.univ.filter fun i => flag i = true)
      (Submonoid.one_mem _)).1 flag k

/-- Bind the open word to A. The probability and both counts refer to this
same experiment, including one initial preparation even at k = 0. -/
theorem event_spec {A : Matrix I I ℂ} (hA : A ∈ unitaryGroup I ℂ)
    (z : I) (flag : I → Bool) (k : ℕ) :
    let S := Finset.univ.filter fun i => flag i = true
    let a := MeasureProb (ApplyGate A (Ket z)) S
    let p := event z flag k
    (p.bind A hA).prob 1 (Ket z) true =
      Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 ∧
      p.queries = 2*k+1 ∧ p.gates = 2*k := by
  intro S a p
  refine ⟨?_, counts _ _ _ _⟩
  have h := born_probability hA z S k
  rw [(prepared_aa_actual_circuit A z S k hA).2.2.2] at h
  rw [show p = event z flag k from rfl, event, prob_shot]
  exact h

end Qatlib.Concepts.AmplitudeCore.CountedPower
