/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.QueryBudget

@[expose] public section

/-!
# Quantum search with two-sided checking errors

The fixed circuit realizes the task in [HoyerMoscaDeWolf2003, pp. 4, 7].
Its output event includes the no-solutions case, and its query budget
is uniform over all underlying checker implementations.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- A positive count is equivalent to the existence of a marked index. -/
theorem count_pos (f : I → Bool) : 0 < count f ↔ ∃ i, f i = true := by
  simp [count, Finset.card_pos, Finset.Nonempty]

/-- A correct response is a marked index if one exists, and otherwise none.
Only the success predicate has access to the hidden labels. -/
def correct (f : I → Bool) (z : Option I) : Bool :=
  if count f = 0 then z.isNone else returned f z

/-- A nonempty response is correct exactly when its address is marked. -/
theorem correct_some (f : I → Bool) (i : I) : correct f (some i) = f i := by
  by_cases h : f i
  · have ht := (count_pos f).mpr ⟨i, h⟩
    simp [correct, returned, ht.ne']
  simp [correct, returned, h]

/-- An empty response is correct exactly when no marked address exists. -/
theorem correct_none (f : I → Bool) : correct f none = true ↔ ∀ i, f i = false := by
  have h : count f = 0 ↔ ∀ i, f i = false := by
    rw [show count f = 0 ↔ ¬ 0 < count f by omega, count_pos]
    simp
  simp [correct, returned, h]

variable [DecidableEq I]

/-- A single stage that includes the useful round succeeds with probability
at least nine tenths. When the set is empty the same is true of every stage. -/
theorem stage_success (h : V.Reliable x f) (i₀ : I) (s : ℕ)
    (hs : 0 < count f → target (Fintype.card I) (count f) ≤ s) :
    9 / 10 ≤ (stage V i₀ s).prob x (correct f) := by
  let P := stage V i₀ s
  have hw : P.wrong x f ≤ 1 / 512 :=
    (stage_wrong h i₀ s).trans (mul_le_of_le_one_right (by norm_num) (tolerance_bounds s).2)
  have hp := P.partition x f
  by_cases ht : count f = 0
  · have hf : ∀ i, f i = false := (correct_none f).mp (by simp [correct, ht])
    have hn : P.prob x (returned f) = 0 := by
      have hb : returned f = fun _ => false := by
        funext z
        cases z <;> simp [returned, hf]
      simp [hb, Experiment.prob, mass]
    have he : correct f = Option.isNone := by funext z; simp [correct, ht]
    rw [he]
    change 9 / 10 ≤ P.miss x
    linarith
  have ht' := Nat.pos_of_ne_zero ht
  have hm : P.miss x ≤ 1 / 16 := stage_miss h i₀ s ht' (hs ht')
  have he : correct f = returned f := by funext z; simp [correct, ht]
  rw [he]
  change 9 / 10 ≤ P.prob x (returned f)
  linarith

/-- One search circuit, chosen without knowing the input or the number
of solutions, uses at most 320000 √n checker calls and returns a correct
answer with probability at least 9/10 on every reliable instance.
The same circuit and the same call count witness both assertions. -/
theorem bounded_error_search (V : Verifier X I W) (i₀ : I) :
    ((search V i₀).calls : ℝ) ≤ budget * Real.sqrt (Fintype.card I) ∧
    ∀ (x : X) (f : I → Bool), V.Reliable x f →
      9 / 10 ≤ (search V i₀).prob x (correct f) :=
  ⟨search_calls V i₀, fun _ _ h => stage_success h i₀ _ fun _ => target_le_last _ _⟩

end Qatlib.Papers.BndErrSearch03.MainResults.Search
