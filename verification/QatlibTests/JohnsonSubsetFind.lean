module

import Qatlib.Concepts.SubsetWalk.JohnsonFind.MeasuredSearch

/-!
# Johnson subset find consumers

These examples use the six actual two-element subsets of a four-element ground set. A
marked family with a single member has mass one sixth, and a two-query cache update
changes the stored values along one edge and can be reversed.
-/

set_option warningAsError true

namespace QatlibTests.JohnsonSubsetFind

open Qatlib.Concepts.SubsetWalk.JohnsonFind
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.WalkFind.UniformThree

/-- The subset before the swap. -/
private def before : Vertex 4 2 := ⟨{0, 1}, by decide⟩

/-- The subset after the swap. -/
private def after : Vertex 4 2 := ⟨{1, 2}, by decide⟩

/-- The concrete value oracle returns the same nonzero bit at two different addresses. -/
private def values (i : Fin 4) (_ : Fin 1) : Bool := i == 1 || i == 2

/-- The update replaces one label and hence is an actual Johnson edge. -/
private def edge : Edge 4 2 := ⟨(before, after), by decide⟩

example : before ≠ after := by decide

example : MeasureProb (uniformState 4 2) {after} = 1 / 6 := by
  rw [uniform_marked_mass (by decide)]
  norm_num [Nat.choose]

example : packedCache values before.1 ≠ packedCache values after.1 := by decide

example : (1 : Fin 4) ∈ after.1 ∧ (2 : Fin 4) ∈ after.1 ∧
    (1 : Fin 4) ≠ 2 ∧ values 1 0 = values 2 0 := by decide

example : querySlots values before.1.toList (fun _ => false) = packedCache values before.1 :=
  (setup_query_word values before).1

example : querySlots values [2, 0] (packedCache values before.1) = packedCache values after.1 ∧
    querySlots values [0, 2] (packedCache values after.1) = packedCache values before.1 :=
  update_query_word values edge (by decide) (by decide)

/-- The same two slot queries update the cache on the edge ket, keeping its label. -/
example :
    ApplyGate (coherentSlotWord values [fun _ => 2, fun _ => 0])
      (Ket (edge, packedCache values before.1)) = Ket (edge, packedCache values after.1) := by
  rw [coherent_slot_word_ket]
  exact congrArg (fun cache => Ket (edge, cache))
    (update_query_word values edge (by decide) (by decide)).1

example : readJohnsonVertex (M := 2) (a := 1) (b := 1)
    ((fun _ => 0), (false, (after, before), packedCache values after.1)) = after := rfl

example : decodeJohnson (M := 2) (a := 1) (b := 1) (fun v => decide (v = after))
    ((fun _ => 0), (false, (after, before), packedCache values after.1)) = some after := by
  simp [decodeJohnson, readJohnsonVertex]

example : MeasureProb (johnsonStart values) (johnsonMarked 1 {after}) = 1 / 6 := by
  rw [johnson_start_mass (by decide) (by decide)]
  norm_num [Nat.choose]

example :
    ‖toEuclidean_fromVec
      (noisySearch (johnsonDataWalk values) (johnsonStart values) (M := 2) (k := 1)
        (by decide) (fun t => phaseSearchCheck (johnsonMarked 1 {after}) 2 (1 * (t + 1))) 1 -
      phaseSearchState (johnsonDataWalk values) (johnsonStart values)
        (johnsonMarked 1 {after}) 2 1 1)‖ = 0 := by
  apply le_antisymm _ (norm_nonneg _)
  have hn : Normalized (johnsonStart (r := 2) values) := by
    change MeasureProb _ Finset.univ = 1
    have he : johnsonMarked 1 (Finset.univ : Finset (Vertex 4 2)) = Finset.univ := by
      ext p; simp [johnsonMarked, Qatlib.Concepts.WalkSearch.CountedWalk.dataTagMarked]
    rw [← he, johnson_start_mass (by decide) (by decide), Finset.card_univ, card_vertex]
    norm_num [Nat.choose]
  simpa using noisy_search_distance (johnsonDataWalk values) (johnsonStart values)
    (johnsonMarked 1 {after}) (M := 2) (k := 1) (by decide)
    (johnson_data_walk_unitary (by decide) (by decide) values) hn
    (fun t => phaseSearchCheck (johnsonMarked 1 {after}) 2 (1 * (t + 1)))
    (fun _ => phaseSearchCheck_unitary _ _ _) 0 (by intros; simp [toEuclidean_fromVec]) 1

example : findFull 4 (fun v => decide (v.1 = Finset.univ)) = some (fullVertex 4) :=
  find_full_eq_some _ _ (by simp [fullVertex])

example : findFull 4 (fun _ => false) = none := rfl

#print axioms Qatlib.Concepts.SubsetWalk.JohnsonFind.uniform_marked_mass
#print axioms Qatlib.Concepts.SubsetWalk.JohnsonFind.balanced_johnson_folded_angle
#print axioms Qatlib.Concepts.SubsetWalk.JohnsonFind.coherent_setup_queries
#print axioms Qatlib.Concepts.SubsetWalk.JohnsonFind.coherent_edge_update
#print axioms Qatlib.Concepts.SubsetWalk.JohnsonFind.noisy_find_success
#print axioms Qatlib.Concepts.SubsetWalk.JohnsonFind.johnson_find_window

end QatlibTests.JohnsonSubsetFind
