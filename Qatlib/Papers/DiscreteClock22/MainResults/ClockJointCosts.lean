/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockJointLCU
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Identifier and coefficient budgets for the clock block encoding

For [DiscreteClock22], Section 5.2, each diagonal system table has its
own ceiling count. The clock count is independent. The joint label
register has enough basis states at the binary ceiling of the total
count, and the scale bound includes the finite ceiling overhead.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {I : Type} [Fintype I]

/-- Encoding both selectors in a single address register requires
enough labels for the sum of the system counts and the clock count. -/
theorem joint_card (K : I → ℕ) (L : ℕ) : Fintype.card (ClockChoice K L) = (∑ i, K i) + L := by
  simp [ClockChoice]

/-- A binary register of the stated size holds every actual selector
label, including when the number of labels is not a power of two. -/
theorem joint_label_bits (K : I → ℕ) (L : ℕ) :
    Nonempty (ClockChoice K L ↪ Fin (2 ^ Nat.clog 2 ((∑ i, K i) + L))) := by
  classical
  have h : Fintype.card (ClockChoice K L) ≤ 2 ^ Nat.clog 2 ((∑ i, K i) + L) := by
    rw [joint_card]
    exact Nat.le_pow_clog (by decide) _
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb h)⟩

private theorem step_ceil {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    x ≤ δ * (⌈x / δ⌉₊ : ℝ) ∧ δ * (⌈x / δ⌉₊ : ℝ) ≤ x + δ := by
  have hlo := Nat.le_ceil (x / δ)
  have hhi := (Nat.ceil_lt_add_one (div_nonneg hx hδ.le)).le
  constructor
  · simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hlo
  · have h := (le_div_iff₀ hδ).mp (by rwa [add_div, div_self hδ.ne'] :
      (⌈x / δ⌉₊ : ℝ) ≤ (x + δ) / δ)
    simpa only [mul_comm δ] using h

/-- The exact product circuit with ceiling-sized tables has the operator
norm error of Eq. (107) and a coefficient-mass bound of Eq. (108), with
one quantization step charged for each ceiling. -/
theorem joint_ceil_word {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [DecidableEq I]
    (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ) (hU : ∀ i, U i ∈ Matrix.unitaryGroup S ℂ)
    (M : I → ℝ) (hM0 : ∀ i, 0 ≤ M i) (hM : ∀ i j, |α i j| ≤ M i) (J : ℕ)
    {δ γ T : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hT : 0 < T)
    (l₀ : ClockChoice (fun i => ⌈M i / δ⌉₊) ⌈(2 * Real.pi * (J : ℝ) / T) / γ⌉₊) :
    let K := fun i => ⌈M i / δ⌉₊
    let L := ⌈(2 * Real.pi * (J : ℝ) / T) / γ⌉₊
    let c := clockJointCoef K L δ γ
    BlockEncoding (clockJointOp α U J T)
      (coefficientLCUUnitary c (clockJointSel α U K L J δ γ T) l₀)
      (prepareLift (Ket l₀)) (prepareLift (Ket l₀))
      (coefficientMass c) ((Fintype.card I : ℝ) * (2 * δ) + 2 * γ) ∧
      coefficientMass c ≤ (∑ i, M i) + 2 * Real.pi * (J : ℝ) / T + (Fintype.card I : ℝ) * δ + γ := by
  dsimp only
  have hc0 : 0 ≤ 2 * Real.pi * (J : ℝ) / T := by positivity
  have hc := step_ceil hc0 hγ
  have hs (i : I) := step_ceil (hM0 i) hδ
  rw [joint_coef_mass _ _ hδ hγ]
  constructor
  · exact joint_encoding α U hU _ _ J l₀ hδ hγ hT (fun i j => (hM i j).trans (hs i).1) hc.1
  · have hsys : δ * (∑ i, (⌈M i / δ⌉₊ : ℝ)) ≤ (∑ i, M i) + (Fintype.card I : ℝ) * δ := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i, (M i + δ) := Finset.sum_le_sum (fun i _ => (hs i).2)
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    linarith [hc.2]

end Qatlib.Papers.DiscreteClock22.MainResults
