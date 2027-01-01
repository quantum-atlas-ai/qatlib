/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One fresh bit per step with all earlier controls

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

/-- The register of q binary records in the deferred circuit. -/
abbrev Flags (q : ℕ) := Fin q → Bool

/-- No preceding hit. -/
def clear (i : Fin q) (w : Flags q) : Prop := ∀ k, k < i → w k = false

instance (i : Fin q) (w : Flags q) : Decidable (clear i w) := by
  unfold clear
  infer_instance

/-- Only the current bit is changed. -/
def flipAt (i : Fin q) (w : Flags q) : Flags q := Function.update w i (!w i)

/-- A current-bit flip cannot affect any earlier control. -/
theorem independent (i : Fin q) (w : Flags q) : clear i (flipAt i w) ↔ clear i w := by
  unfold clear
  constructor <;> intro h k hk <;>
    simpa [flipAt,Function.update_of_ne hk.ne] using h k hk

/-- Toggle the new bit on a marked input, controlled by all past zeroes. -/
def toggleAt (i : Fin q) (w : Flags q) := if clear i w then flipAt i w else w

/-- Reversibility on arbitrary histories, reachable or otherwise. -/
theorem twice (i : Fin q) : Function.Involutive (toggleAt i) := by
  intro w
  by_cases h : clear i w
  · unfold toggleAt
    rw [ite_eq_left h,ite_eq_left ((independent i w).mpr h)]
    simp [flipAt]
  · simp [toggleAt,h]

/-- Exactly one nonzero bit for a first hit. -/
def singletonFlag (i : Fin q) : Flags q := fun k => decide (k = i)

/-- The author's q flag implementation. The diffusion also tests the current bit. -/
def flags (q : ℕ) : Record q (Flags q) where
  start := fun _ => false
  hit := singletonFlag
  distinct := by
    intro i j h
    simpa [singletonFlag] using congrFun h i
  separate i h := by simpa [singletonFlag] using congrFun h i
  write := toggleAt
  reverses := twice
  fresh i := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [toggleAt,clear,flipAt,singletonFlag]
    · simp [toggleAt,clear,flipAt,singletonFlag,hk,Function.update_of_ne]
  fixed i j h := by
    have hh : ¬ clear i (singletonFlag j) := by
      intro ht
      simpa [singletonFlag] using ht j h
    simp [toggleAt,hh]
  enabled i w := decide (clear i w ∧ w i = false)
  on_zero _ := by simp [clear]
  off_hit i j h := by
    rcases h.eq_or_lt with rfl | hj
    · simp [singletonFlag]
    · have hh : ¬ clear i (singletonFlag j) := by
        intro ht
        simpa [singletonFlag] using ht j hj
      simp [hh]

/-- The first ancilla and the q flags span 2^(q+1) dimensions. -/
theorem dimension (q : ℕ) : Fintype.card (Flags q × Bool) = 2^(q+1) := by
  simp [Flags,pow_succ]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
