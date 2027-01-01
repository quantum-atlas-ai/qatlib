/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Window.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full Laurent-window characterization of invariant insertion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}



theorem recover [NeZero n] (h : QSeqExists n k) : PolySeqExists n k := by
  have hn := NeZero.pos n
  by_cases hzero : k = 0
  · subst k
    exact (polyseq_zero_queries n hn).mpr ((qseq_zero_queries n hn).mp h)
  obtain ⟨Q, hs, hh, hp, hm, h₀, hl⟩ := h
  choose P hP using choose_factor (Nat.pos_of_ne_zero hzero) Q hs hh hp h₀ hl
  refine ⟨P, fun t _ => (hP t).1, (hP 0).2.1 rfl, (hP k).2.2.1 rfl, ?_⟩
  intro t ht hu z hz
  have hnorm := norm_eq_one_of_twisted_root hn t hz
  have he := hm t ht hu z hz
  rw [(hP t).2.2.2 hu z hnorm, (hP (t-1)).2.2.2 (by omega) z hnorm] at he
  have hr := Complex.ofReal_injective he
  nlinarith [norm_nonneg ((P t).eval z), norm_nonneg ((P (t-1)).eval z)]

theorem exact_iff (n k : ℕ) [NeZero n] : ExactInvariantAlgorithm n k ↔ QSeqExists n k :=
  ⟨fun h => embed ((Momentum.program_iff n k).mp h),
    fun h => (Polynomials.equivalence n k).mpr (recover h)⟩

/-- Every feasible complex Hermitian program has a feasible real symmetric
representative with the same list size and number of queries. -/
theorem real_iff (n k : ℕ) [NeZero n] : QSeqExists n k ↔ exactTIProgram n k :=
  (exact_iff n k).symm.trans (Momentum.program_iff n k)

theorem original_equivalence (n k : ℕ) [NeZero n] : PolySeqExists n k ↔ QSeqExists n k :=
  (Polynomials.equivalence n k).symm.trans (exact_iff n k)

end Qatlib.Papers.OrderedInsert99.MainResults.Window
