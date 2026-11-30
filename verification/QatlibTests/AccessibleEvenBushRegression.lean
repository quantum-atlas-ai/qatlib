/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DecisionTrees97.ClassicalWord.AccessibleOracle

/-!
# Consumer checks for the even-bush accessible oracle

A four-bit hidden word exercises the complete family, the endpoint premises, the oracle-driven
procedure, its expected budget and its separation from deterministic query trees. A three-bit
word shows that the parity premise is not vacuous.
-/

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.AccessibleEvenBush

open Qatlib.Papers.DecisionTrees97.ClassicalWord.LevelPred
open Qatlib.Papers.DecisionTrees97.ClassicalWord.AccessibleOracle
open Qatlib.Papers.DecisionTrees97.AdaptiveRecovery (pexp)
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs (QueryTree run)
open scoped ENNReal

/-- A four-bit hidden word `1010`. -/
private def w4 : Fin 4 → Bool := fun i => decide ((i : ℕ) % 2 = 0)

/-- A three-bit hidden word `101`. -/
private def w3 : Fin 3 → Bool := fun i => decide ((i : ℕ) % 2 = 0)

/-- The three-bit query `100`. -/
private def x3 : Fin 3 → Bool := Fin.snoc (Fin.init w3) (!(w3 (Fin.last 2)))

/-- The predicate the process calls for `w4`. -/
private def prev4 : (Fin 4 → Bool) → Bool := evenBushPrev w4

/-- The family's last level for `w4` with endpoint bit `c`. -/
private def last4 (c : Bool) : ((Fin 3 → Bool) × Bool) → Bool := evenBushLast c w4

/-- The staged predicate of `w4` satisfies the reachable-stage promise. -/
private theorem promise4 : StagePromise (flagAt 0) 4 prev4 :=
  stagePromise_lvlAuxF 4 (flagAt 0) w4

/-- Levels below the penultimate one are void; the last level is one-hot. -/
example (x : Fin 2 → Bool) (y : Fin 4 → Bool) :
    evenBushFamily true w4 2 x = true ∧ evenBushFamily true w4 4 y = decide (y = w4) := by
  refine ⟨evenBushFamily_below true w4 (by decide) x, ?_⟩
  rw [evenBushFamily_last, evenBushEnd]
  rfl

/-- The family supports its hidden word exactly when the endpoint exists. -/
example :
    w4 ∈ familySupport (evenBushFamily true w4) 4 ∧
      familySupport (evenBushFamily false w4) 4 = (∅ : Set (Fin 4 → Bool)) := by
  rw [evenBushFamily_support true w4, evenBushFamily_support false w4]
  exact ⟨by simp, by simp⟩

/-- Every outcome of the oracle-driven procedure recovers the hidden word when the endpoint
exists. -/
example : ∀ o ∈ (accessibleFull prev4 (last4 true) promise4).support, o.1.1 = w4 :=
  fun _ ho => accessibleFull_recover prev4 (last4 true) w4 rfl promise4
    (fun _ h => evenBushLast_onehot true w4 h)
    (evenBushLast_hit w4) ho

/-- Without an endpoint the decision bit is `false` on every outcome. -/
example : ∀ o ∈ (accessibleFull prev4 (last4 false) promise4).support, o.1.2 = false := by
  intro o ho
  rw [accessibleFull_decides prev4 (last4 false) w4 rfl promise4
    (fun p h i => evenBushLast_prefix_promise false w4 p h i) ho]
  simp [last4, evenBushLast, evenBushEnd]

/-- The expected number of oracle calls is at most `4 * 3 + 2`. -/
example :
    pexp (accessibleFull prev4 (last4 true) promise4) (fun o => ((o.2 : ℕ) : ℝ≥0∞)) ≤
      ((14 : ℕ) : ℝ≥0∞) :=
  accessibleFull_exp prev4 (last4 true) w4 rfl promise4

/-- The stopping time is unbounded. -/
example (B : ℕ) : ∃ o ∈ (accessibleFull prev4 (last4 true) promise4).support, B ≤ o.2 :=
  accessibleFull_unbounded prev4 (last4 true) w4 rfl promise4 B

/-- The procedure is not the run of a deterministic query tree of any finite depth. -/
example :
    accessibleFull prev4 (last4 true) promise4 ≠
      PMF.pure (run (fun (_ : Unit) => true) (QueryTree.leaf (w4, true))) :=
  accessibleFull_ne_run prev4 (last4 true) w4 rfl promise4 (fun (_ : Unit) => true)
    (QueryTree.leaf _)

/-- The query `100` agrees with the three-bit word `101` below its last bit and differs
there. For an odd word length the family's penultimate level passes it while the predicate the
process calls refuses it: the parity premise is not vacuous. -/
example : evenBushPrev w3 x3 = false ∧ evenBushFamily false w3 2 (Fin.init x3) = true := by
  refine evenBushPrev_part_company false w3 x3 (Fin.init_snoc _ _) ?_ (by decide)
  show Fin.snoc (Fin.init w3) (!(w3 (Fin.last 2))) (Fin.last 2) ≠ w3 (Fin.last 2)
  rw [Fin.snoc_last]
  exact Bool.not_ne_self _

#print axioms evenBushFamily_support
#print axioms evenBushPrev_part_company
#print axioms accessibleFull_eq
#print axioms accessibleFull_recover
#print axioms accessibleFull_decides
#print axioms accessibleFull_exp
#print axioms accessibleFull_ne_run

end QatlibTests.AccessibleEvenBush
