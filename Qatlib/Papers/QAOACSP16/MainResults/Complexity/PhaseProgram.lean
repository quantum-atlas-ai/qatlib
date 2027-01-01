/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.ParityWord
public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Drive

@[expose] public section

/-!
# Compile the entire signed cost into a list of elementary gates

Every support is enumerated once and the number of gates is the
sum of the certified parity-word counts. The input parameter at a
clause may change its angle, never its support or its gate count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix Readout PredicateFour.Typicality
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V P : Type} [DecidableEq V] [Fintype V] [Fintype P] {m k : ℕ}
variable (A : Drive V P m) (ω : Fin m → P) (γ : ℝ)

/-- Number of gates for the phase, before the mixer. -/
def phaseSize := ∑ i, (2*(A.support i).card-1)

/-- The actual sequence obtained by concatenating the parity words. -/
def costWord (order : List (Fin m)) : List (Step (V → Bool)) :=
  order.flatMap fun i => listed (A.amplitude i (ω i)) γ (A.support i).toList

/-- Term of the signed preparation Hamiltonian. -/
def piece (i : Fin m) :=
  driver fun x => A.amplitude i (ω i) * charFun (A.support i) x

omit [DecidableEq V] in
/-- The Hamiltonian is the sum of the given local terms. -/
theorem piece_sum : (∑ i, piece A ω i) = driver (A.cost ω) := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  by_cases h : x = y <;> simp [piece,driver,Drive.cost,h]

/-- Every partial program implements its indicated commuting sum. -/
theorem cost_word_spec (order : List (Fin m)) (hn : order.Nodup) :
    Implements Finset.univ (costWord A ω γ order)
      (evolve γ (∑ i ∈ order.toFinset, piece A ω i))
      (∑ i ∈ order.toFinset, (2*(A.support i).card-1)) := by
  induction order with
  | nil =>
    simpa [costWord,evolve,NormedSpace.exp_zero] using! Implements.empty (Finset.univ : Finset V)
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have ha := (parity_spec (A.amplitude i (ω i)) γ (A.active i)).widen (Finset.subset_univ _)
    have hc := Commute.sum_right is.toFinset (piece A ω) (piece A ω i)
      (fun _ _ => diagonal_comm _ _)
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),
      Finset.sum_insert (by simpa using hi),add_comm (piece A ω i),evolve_add γ hc.symm]
    exact ha.append (ih hn)

/-- Actual phase program in clause order, on the original register. -/
theorem phase_spec :
    Implements Finset.univ (costWord A ω γ (List.finRange m))
      (evolve γ (driver (A.cost ω))) (phaseSize A) := by
  have h : (List.finRange m).toFinset = Finset.univ := by ext;simp
  simpa only [h,piece_sum,phaseSize] using cost_word_spec A ω γ _ (List.nodup_finRange m)

omit [DecidableEq V] [Fintype V] in
/-- A fixed arity cap gives a linear number of elementary phase gates. -/
theorem size_le (hw : ∀ i, (A.support i).card ≤ k) :
    phaseSize A ≤ m*(2*k-1) := by
  have h (i : Fin m) : 2*(A.support i).card-1 ≤ 2*k-1 := by have := hw i;omega
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
