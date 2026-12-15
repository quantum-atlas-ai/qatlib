/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Inference.BinaryKikuchi.SparseAccess
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-energy mass, voting, and end-to-end work

[FontanaEtAl2025EndToEnd], Propositions 3.4–3.5, Section 3.2, and Equation (4.1).
The spectral calculation takes the spectral weights and eigenvalue bound as
inputs. The actual circuit construction and finite-sample analysis are external.
-/

@[expose] public section

namespace Qatlib.Papers.TensorE2E25.DetectRecover

open Qatlib.Concepts.BinaryKikuchi.SparseAccess

/-- A lower bound on the mass above a threshold, from average energy and a spectral cap. -/
theorem highEnergy_mass_bound {J : Type*} [Fintype J] (e p : J → ℝ) (threshold cap : ℝ)
    (hp : ∀ j, 0 ≤ p j) (total : ∑ j, p j = 1) (upper : ∀ j, e j ≤ cap)
    (gap : threshold < cap) :
    ((∑ j, p j * e j) - threshold) / (cap - threshold) ≤
      ∑ j, if threshold ≤ e j then p j else 0 := by
  apply (div_le_iff₀ (sub_pos.mpr gap)).2
  have termBound (j : J) : p j * e j ≤
      p j * threshold + (if threshold ≤ e j then p j else 0) * (cap - threshold) := by
    split
    · calc
        p j * e j ≤ p j * cap := mul_le_mul_of_nonneg_left (upper j) (hp j)
        _ = _ := by ring
    · have h : e j ≤ threshold := le_of_lt (lt_of_not_ge ‹¬ threshold ≤ e j›)
      simpa using mul_le_mul_of_nonneg_left h (hp j)
  have summed := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => termBound j
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, total, one_mul] at summed
  linarith

/-- Binary mask for the two coordinates used in a voting entry. -/
def pairMask {n : Nat} (i j : Fin n) : Bits n := fun k => decide (k = i ∨ k = j)

/-- Classical voting entry for real amplitudes in the fixed-weight sector. -/
def voteEntry {n level : Nat} [Fintype (Sector n level)]
    (v : Sector n level → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else
    ∑ u, ∑ w, if maskXor u.val w.val = pairMask i j then v u * v w else 0

/-- The voting matrix is symmetric in its two classical output coordinates. -/
theorem voteEntry_symmetric {n level : Nat} [Fintype (Sector n level)]
    (v : Sector n level → ℝ) (i j : Fin n) : voteEntry v i j = voteEntry v j i := by
  have masks : pairMask i j = pairMask j i := by
    funext k
    simp [pairMask, or_comm]
  by_cases h : i = j
  · subst j
    rfl
  · simp [voteEntry, h, Ne.symm h, masks]

/-- Additive work in any common unit, including acquisition and loading of observed entries.
The scan, phase, and preparation counters are costs for their individual invocations. -/
structure Work where
  observations : Nat
  samplePerObservation : Nat
  loadPerObservation : Nat
  sweepsPerBlock : Nat
  workPerScanStep : Nat
  phaseCallsPerAttempt : Nat
  preparationsPerAttempt : Nat
  workPerPreparation : Nat
  attempts : Nat
  readoutWork : Nat
  classicalPostprocessing : Nat

/-- Work for the serial sum of the declared stages, charging every sparse scan. -/
def Work.total (w : Work) : Nat :=
  w.observations * (w.samplePerObservation + w.loadPerObservation) +
    w.attempts * (w.phaseCallsPerAttempt *
      (w.sweepsPerBlock * (w.observations * w.workPerScanStep)) +
      w.preparationsPerAttempt * w.workPerPreparation) + w.readoutWork + w.classicalPostprocessing

/-- Unit sampling and loading costs contribute at least two units per observed entry. -/
theorem Work.input_lower_bound (w : Work) (sample : 1 ≤ w.samplePerObservation)
    (load : 1 ≤ w.loadPerObservation) : w.observations * 2 ≤ w.total := by
  have h : 2 ≤ w.samplePerObservation + w.loadPerObservation := Nat.add_le_add sample load
  apply (Nat.mul_le_mul_left _ h).trans
  unfold Work.total
  omega

end Qatlib.Papers.TensorE2E25.DetectRecover
