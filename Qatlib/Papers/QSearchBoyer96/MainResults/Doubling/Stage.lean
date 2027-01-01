/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Threshold
public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Zero
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Stage probabilities for a first-trigger doubling program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- The physical sampler at grid 2, 4, 8, ... . -/
def stage (hN : 0 < N) (S : Finset (Fin N)) (i : ℕ) :=
  law hN S (adaptiveGrid_two i)

/-- Labels ending a call at this stage. -/
def stops (k i : ℕ) : Finset (Fin (adaptiveGrid i)) :=
  Finset.univ.filter (ready k)

/-- The chance of passing to the next independent call. -/
def delay (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin (adaptiveGrid i) => ¬ready k z), (stage hN S i).prob z

/-- Total mass of the stopping labels at one stage. -/
def exitMass (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) : ℝ :=
  ∑ z ∈ stops k i, (stage hN S i).prob z

variable (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ)

theorem partition : exitMass hN S k i + delay hN S k i = 1 := by
  rw [exitMass,stops,delay,Finset.sum_filter_add_sum_filter_not]
  exact (stage hN S i).sum_one

theorem delay_nonneg : 0 ≤ delay hN S k i :=
  Finset.sum_nonneg fun _ _ => (stage hN S i).nonneg _

theorem exit_nonneg : 0 ≤ exitMass hN S k i :=
  Finset.sum_nonneg fun _ _ => (stage hN S i).nonneg _

theorem delay_le : delay hN S k i ≤ 1 := by
  linarith only [partition hN S k i,exit_nonneg hN S k i]

/-- The early exit probability is quadratically small, uniformly through
the arbitrarily long prefix of very coarse grids. -/
theorem early (hk : 0 < k) :
    exitMass hN S k i ≤ signal N S.card (adaptiveGrid i) ^ 2 := by
  let z : Fin (adaptiveGrid i) := ⟨0,adaptiveGrid_pos i⟩
  have he : ¬ready k z := by
    rw [ready,zero_bin]
    exact not_le.mpr (by positivity)
  have hu : (stage hN S i).prob z ≤ delay hN S k i :=
    Finset.single_le_sum (f := (stage hN S i).prob) (fun a _ => (stage hN S i).nonneg a)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  have hl : 1 - signal N S.card (adaptiveGrid i)^2 ≤ (stage hN S i).prob z :=
    no_signal hN S (adaptiveGrid_two i)
  linarith only [partition hN S k i,hu,hl]

/-- With no marked items the only reachable branch keeps doubling. -/
theorem empty_delay (hk : 0 < k) (hS : S.card = 0) : delay hN S k i = 1 := by
  have he := early hN S k i hk
  rw [signal_sq,hS,Nat.cast_zero,mul_zero] at he
  linarith only [partition hN S k i,exit_nonneg hN S k i,he]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
