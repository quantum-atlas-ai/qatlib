/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GrpCommTest05.MainResults.HammingCoupling
public import Mathlib.Data.Fintype.Prod

/-! # One step of the lazy tuple coupling

The coupled walk in [Magniez and Nayak, Lemma 3][MagniezNayak2005] shares its
lazy coin, position and replacement index. If the replacement index is already
present, the selected position exchanges entries with that index's position.
The two length-two tuples `(0,1)` and `(0,2)` on four indices coalesce in only
three of the sixteen equally weighted choices.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.GrpCommTest05.MainResults

open Qatlib.Papers.GrpCommTest05.MainResults (hamming)

/-- Update a position by inserting the given index or exchanging it with its existing occurrence. -/
def swapOrReplace {l k : ℕ} (u : Fin l → Fin k) (i : Fin l) (j : Fin k) : Fin l → Fin k :=
  fun p => if p = i then j else if u p = j then u i else u p

/-- A lazy choice consists of an activity bit, a position and a generator index. -/
abbrev LazyChoice := Bool × Fin 2 × Fin 4

/-- The two tuples use the same choice, including the common decision to stay in place. -/
def lazyPairStep (u v : Fin 2 → Fin 4) (sample : LazyChoice) :
    (Fin 2 → Fin 4) × (Fin 2 → Fin 4) :=
  if sample.1 then
    (swapOrReplace u sample.2.1 sample.2.2, swapOrReplace v sample.2.1 sample.2.2)
  else (u, v)

/-- The left starting tuple, using zero-based indices. -/
def lazyExampleLeft (i : Fin 2) : Fin 4 := if i = 0 then 0 else 1

/-- The right starting tuple, sharing just its first index with the left tuple. -/
def lazyExampleRight (i : Fin 2) : Fin 4 := if i = 0 then 0 else 2

/-- In the example, both tuples have distinct indices and their distance is one. -/
theorem lazy_example_initial :
    Function.Injective lazyExampleLeft ∧ Function.Injective lazyExampleRight ∧
      hamming lazyExampleLeft lazyExampleRight = 1 := by
  decide

/-- The choices that strictly decrease the Hamming distance in the example. -/
def lazyDecreasingChoices : Finset LazyChoice :=
  Finset.univ.filter fun sample =>
    let (u, v) := lazyPairStep lazyExampleLeft lazyExampleRight sample
    hamming u v < hamming lazyExampleLeft lazyExampleRight

/-- Exactly the three active updates of the second coordinate to a nonzero index coalesce. -/
theorem lazy_example_decreasing_choices :
    lazyDecreasingChoices = {(true, 1, 1), (true, 1, 2), (true, 1, 3)} := by
  decide

/-- The probability (3/16) lies below the printed (d/(2l)) for the lazy coupling in
[Magniez and Nayak, Lemma 3][MagniezNayak2005]. -/
theorem lazy_decrease_probability_counterexample :
    let probability := (lazyDecreasingChoices.card : ℚ) / Fintype.card LazyChoice
    let claimed := (hamming lazyExampleLeft lazyExampleRight : ℚ) / (2 * 2)
    probability = 3 / 16 ∧ probability < claimed := by
  have hcard : lazyDecreasingChoices.card = 3 := by decide
  have htotal : Fintype.card LazyChoice = 16 := by decide
  dsimp only
  rw [hcard, htotal, lazy_example_initial.2.2]
  norm_num

end Qatlib.Papers.GrpCommTest05.MainResults
