/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Signal
public import Qatlib.Papers.QAOAOrig14.MainResults.Program

@[expose] public section

/-!
# Realize the Max E3LIN2 objective as an actual three-local clause program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable (A : E3Instance n)

/-- Each predicate uses exactly its triple of wires. Absent equations
are not put on the execution list. -/
def clauses : Clauses (Fin n) (↥(presentTriples A)) where
  wires i := i.val.sites
  sat i x := decide (A.ClauseSat x i.val)
  local_read i x y h := by
    have h₁ := h i.val.first ((i.val.mem_sites _).mpr (.inl rfl))
    have h₂ := h i.val.second ((i.val.mem_sites _).mpr (.inr (.inl rfl)))
    have h₃ := h i.val.third ((i.val.mem_sites _).mpr (.inr (.inr rfl)))
    simp [E3Instance.ClauseSat,E3Instance.clauseSign,bitSign,h₁,h₂,h₃]

/-- The cost register has one equation for every present triple. -/
theorem count : Fintype.card (↥(presentTriples A)) = A.numEquations :=
  Fintype.card_coe _

/-- The integer satisfaction count is the uncentered cost of the
scheduled clause program. -/
theorem cost (x : Basis n) : (clauses A).cost x = (A.satisfiedCount x : ℝ) := by
  have he : (Finset.univ.filter (fun p => A.ClauseSat x p)) =
      (presentTriples A).filter (fun p => A.ClauseSat x p) := by
    apply Finset.ext; intro p
    rw [Finset.mem_filter,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
      presentTriples,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    exact ⟨fun h => ⟨h.1,h⟩,fun h => h.2⟩
  rw [E3Instance.satisfiedCount,he,Clauses.cost]
  have hs (i : ↥(presentTriples A)) :
      (clauses A).score i x = if A.ClauseSat x i.val then (1:ℝ) else 0 := by
    simp [Clauses.score,clauses]
  simp_rw [hs]
  change (∑ i ∈ (presentTriples A).attach, if A.ClauseSat x i.val then (1:ℝ) else 0) = _
  rw [Finset.sum_attach (f := fun p => if A.ClauseSat x p then (1:ℝ) else 0),
    Finset.sum_boole]

/-- The shift in energy from omitting the constant term in (5). -/
theorem shift (x : Basis n) :
    (clauses A).cost x = A.objectiveValue x + (A.numEquations:ℝ)/2 := by
  rw [cost,A.objectiveValue_eq,sub_add_cancel]

/-- The schedule executes the physical uncentered unitary with m+n gates
in m+1 slots from the supplied uniform state. -/
theorem schedule (β γ : ℝ) :
    Schedule.Runs 3 ((clauses A).program 1 (fun _ => β) (fun _ => γ))
      (step β γ (clauses A).cost) (A.numEquations+1) (A.numEquations+n) := by
  have h := (clauses A).program_runs (p := 1) (k := 3) (fun i => i.val.sites_card.le)
    (fun _ => β) (fun _ => γ)
  simpa only [show max (1:ℕ) 3 = 3 by decide,count,Fintype.card_fin,one_mul,mul_one,circuit,Matrix.one_mul] using h

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
