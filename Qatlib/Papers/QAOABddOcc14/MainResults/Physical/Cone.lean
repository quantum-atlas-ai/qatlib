/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.State
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Covariance

@[expose] public section

/-!
# One-step locality for the actual clause gates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical



open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Matrix
open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V J : Type} [DecidableEq V] [Fintype V] [Fintype J] [DecidableEq J]
  (C : Clauses V J)

/-- All equations that can enter the readout of a clause after one layer. -/
def adjacent (i : J) : Finset J :=
  Finset.univ.filter fun j => ¬ Disjoint (C.wires j) (C.wires i)

/-- Wires of the neighbouring equations, with the original support included. -/
def zone (i : J) : Finset V := C.wires i ∪ (adjacent C i).biUnion C.wires

omit [Fintype J] [DecidableEq J] in
/-- An operator supported on S commutes with a clause Hamiltonian that reads
none of S. This uses the actual dependence of the predicate on its wires. -/
theorem commute_clause {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : ActsOn S A) (j : J) (h : Disjoint (C.wires j) S) :
    Commute A (driver (C.score j)) := by
  change A * _ = _ * A
  ext x y
  rw [driver,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases ha : A x y = 0
  · rw [ha,zero_mul,mul_zero]
  have he : C.sat j x = C.sat j y := by
    refine C.local_read j _ _ fun v hv => ?_
    by_contra hh
    exact ha (hA.off_diagonal (Finset.disjoint_left.mp h hv) hh)
  rw [Clauses.score,Clauses.score,he,mul_comm]

/-- The marked observable of one physical layer acts only on its zone. -/
theorem local_pull (i : J) (β γ : ℝ) :
    ActsOn (zone C i) (pull (step β γ C.cost) (driver (C.score i))) := by
  have hi := C.driver_local i
  have hm := (mix_support β (C.wires i)).pull hi
  have hs : C.wires i ⊆ zone C i := Finset.subset_union_left
  let F := fun j => driver (C.score j)
  have ht : ActsOn (zone C i) (∑ j ∈ adjacent C i, F j) := by
    refine ActsOn.sum _ _ fun j hj => (C.driver_local j).mono ?_
    exact fun _ hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hw⟩)
  rw [step,pull_mul,mix_trim β hi,C.driver_sum,
    trim_evolution F γ (Finset.subset_univ (adjacent C i))
      (fun _ => driver_hermitian _) (fun _ _ => diagonal_comm _ _)
      (fun j _ hj => commute_clause C hm j (by simpa [adjacent] using hj))]
  exact (ht.evolution γ).pull (hm.mono hs)

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
