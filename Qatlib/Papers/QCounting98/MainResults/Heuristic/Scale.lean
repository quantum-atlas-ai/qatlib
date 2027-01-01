/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Priced

@[expose] public section

/-!
# Dependence on the heuristic price cannot be dropped from this implementation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

/-- A deterministic one-seed example. Every seed works. -/
def allTrue : Unit → Bool := fun _ => true

/-- The classical procedure returns after the first trial. -/
theorem one_trial :
    trials Fintype.card_pos allTrue (index (fun _ (_ : Unit) => ())) = 1 := by
  rw [trial_mean]
  simp [allTrue, goodSeeds]

/-- The composed algorithm calls the heuristic to emit its final answer.
Even if all other accesses are free, pricing this call at `n` makes its
expected price greater than `C √n` for some `n`. This is a statement about
the specified reduction, not a lower bound for all search algorithms. -/
theorem terminal_bill (C : ℝ) (hc : 0 ≤ C) :
    ∃ n : ℕ, 0 < n ∧
      ENNReal.ofReal (C * sqrt n) <
        instanceTime Fintype.card_pos allTrue (index (fun _ (_ : Unit) => ()))
          ⟨0, 0, 0, 0, n, n⟩ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C^2)
  have hp : (0 : ℝ) < n := (sq_nonneg _).trans_lt hn
  have he : C < sqrt n := (Real.lt_sqrt hc).mpr hn
  have hs := mul_lt_mul_of_pos_right he (Real.sqrt_pos.mpr hp)
  rw [Real.mul_self_sqrt hp.le] at hs
  refine ⟨n, by exact_mod_cast hp, ?_⟩
  unfold instanceTime
  refine lt_of_lt_of_le ?_ le_add_self
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hs

end Qatlib.Papers.QCounting98.MainResults.Heuristic
