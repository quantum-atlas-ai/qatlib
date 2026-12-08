/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QWalk3Dist13.MainResults.MatchingHitLaw
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QWalk3Dist13

namespace QatlibTests.QWalkMatchingHitLaw

private def pairs : Finset (Fin 4 × Fin 4) :=
  ({0, 1} : Finset (Fin 4)).image (fun i => (i, i))

/-- Each pair in the test matching has the same left and right index. -/
private theorem pairs_diagonal {p : Fin 4 × Fin 4} (hp : p ∈ pairs) : p.1 = p.2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  rfl

/-- The first coordinate identifies every pair in the matching. -/
private theorem pairs_left : Set.InjOn Prod.fst (pairs : Set (Fin 4 × Fin 4)) := by
  intro p hp q hq he
  exact Prod.ext he ((pairs_diagonal hp).symm.trans (he.trans (pairs_diagonal hq)))

/-- The second coordinate identifies every pair in the matching. -/
private theorem pairs_right : Set.InjOn Prod.snd (pairs : Set (Fin 4 × Fin 4)) := by
  intro p hp q hq he
  exact Prod.ext ((pairs_diagonal hp).trans (he.trans (pairs_diagonal hq).symm)) he

/-- Sampling two of four left indices discovers exactly one partner with probability two thirds
when exactly two indices have partners. -/
theorem one_hit_from_two_matched_indices :
    ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
      (fun sample => (matchingHits pairs sample).card = 1)).card : ℝ) / 6 = 2 / 3 := by
  have hp : pairs.card = 2 := by decide
  have hpop : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have h := matching_hit_fraction Finset.univ pairs pairs_left pairs_right (Finset.subset_univ _)
    (size := 2) (hits := 1) (by decide)
  norm_num [hp, hpop, Nat.choose] at h ⊢
  exact h

example :
    ((((Finset.univ : Finset (Fin 4)).powersetCard 1).filter
      (fun sample => (matchingHits pairs sample).card = 2)).card : ℝ) / 4 = 0 := by
  have h := matching_hit_fraction_total Finset.univ pairs pairs_left pairs_right
    (Finset.subset_univ _) 1 2
  have hpop : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  norm_num [hpop, Nat.choose] at h ⊢
  exact h

end QatlibTests.QWalkMatchingHitLaw
