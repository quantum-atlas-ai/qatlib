/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Row.Sensitivity
public import Qatlib.Papers.Influence26.InfluenceBound.Row.Gadget

/-!
# The block inequality from Markov's inequality

`blockInequality_of_markov : MarkovEndpoint → BlockInequality` is the block inequality (Lemma 6.4
of the paper), with Markov's inequality at an endpoint as a hypothesis.

The gadget `G = Row.gadget a x S m c` with `c = 1 - cos (π / m)` is bounded by `1`, has degree at
most `d * m`, and satisfies `G(0) = f x`, `G(e_b) = f (flipSet x (S b))`; the sensitivity lemma
(`Row.sum_abs_sub_unit_le`) then gives the bound `4 (d m)²`.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

open Finset

/-- The block inequality, given Markov's inequality at an endpoint. -/
theorem blockInequality_of_markov : MarkovEndpoint → BlockInequality := by
  intro hM ι _ _ d f hf hdeg x β _ S N m hm hN hNc
  classical
  obtain ⟨a, ha, hfa⟩ := hdeg
  have hc : (0 : ℝ) ≤ 1 - Real.cos (Real.pi / (m : ℝ)) := by
    linarith [Real.cos_le_one (Real.pi / (m : ℝ))]
  have hbd : ∀ z : Cube ι, |∑ T, a T * chi T z| ≤ 1 := fun z => by
    rw [← hfa z]
    exact hf z
  have key := Row.sum_abs_sub_unit_le hM
    (Row.gadget a x S m (1 - Real.cos (Real.pi / (m : ℝ)))) (d * m)
    (Row.abs_gadget_le_one a hbd x S N m _ hc hN hNc)
    (Row.hasDegreeLE_gadget a d ha x S m _)
  have hterm : ∀ b : β, |f x - f (flipSet x (S b))|
      = |Row.gadget a x S m (1 - Real.cos (Real.pi / (m : ℝ))) (Row.zero β)
          - Row.gadget a x S m (1 - Real.cos (Real.pi / (m : ℝ))) (Row.unit b)| := by
    intro b
    rw [Row.gadget_zero, Row.gadget_unit a x S m hm b, ← hfa x, ← hfa (flipSet x (S b))]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  calc ∑ b, |Row.gadget a x S m (1 - Real.cos (Real.pi / (m : ℝ))) (Row.zero β)
          - Row.gadget a x S m (1 - Real.cos (Real.pi / (m : ℝ))) (Row.unit b)|
      ≤ 4 * ((d * m : ℕ) : ℝ) ^ 2 := key
    _ = 4 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        push_cast
        ring

end Qatlib.Papers.Influence26.InfluenceBound
