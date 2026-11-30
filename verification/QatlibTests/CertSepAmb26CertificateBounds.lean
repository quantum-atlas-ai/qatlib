/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CertSepAmb26.MainResults.CertificateBounds

/-!
# Certificate bounds on two-block inputs

The consumer uses tables that hit both positions, a positive DNF input,
a nonempty partial assignment, and a verifier that reads a description bit.
-/

open Qatlib.Papers.CertSepAmb26.MainResults
open Qatlib.Papers.CertSepAmb26.MainResults
open scoped BigOperators

namespace Tests.CertSepAmb26CertificateBounds

/-- Each position list alternates between the two positions. -/
private def table : PosTable 2 := fun _ a => ⟨a.val % 2, by omega⟩

/-- Every nonempty support is hit within the first two entries of each list. -/
private theorem table_good : GoodTable table := by
  have hhit (S : Finset (Fin 2)) (hS : 2 ≤ 3 * S.card) (j : Fin 2) :
      ∃ a : Fin (posLen 2), a.val < 2 ∧ table j a ∈ S := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨⟨p.val, p.isLt.trans (by decide)⟩, p.isLt,
      (show table j ⟨p.val, p.isLt.trans (by decide)⟩ = p by
        exact Fin.ext (Nat.mod_eq_of_lt p.isLt)) ▸ hp⟩
  have hne (S : Finset (Fin 2)) (hS : 2 ≤ 3 * S.card) (j : Fin 2) :
      (Finset.univ.filter (fun a : Fin (posLen 2) => table j a ∈ S)).Nonempty := by
    obtain ⟨a, _, ha⟩ := hhit S hS j
    exact ⟨a, by simp [ha]⟩
  refine ⟨hne, ?_⟩
  intro S hS
  calc
    ∑ j : Fin 2, mOf table j S ≤ ∑ _j : Fin 2, 2 := Finset.sum_le_sum fun j _ => by
      obtain ⟨a, ha, hmem⟩ := hhit S hS j
      have hmin := Finset.min'_le _ a
        (show a ∈ Finset.univ.filter (fun a : Fin (posLen 2) => table j a ∈ S) by
          simp [hmem])
      change (_ : Fin (posLen 2)).val ≤ a.val at hmin
      rw [mOf, dite_eq_left (hne S hS j)]
      omega
    _ ≤ 8 * 2 := by decide

/-- A positive DNF input with a single one in the first block. -/
private def positiveInput : Input 2 := fun i p => decide (i = 0 ∧ p = 0)

/-- The first block satisfies the singleton-support term. -/
private theorem positive_term : TermSat table positiveInput 0 {0} := by
  refine ⟨by decide, ?_, ?_⟩
  · ext p
    simp [blockSupport, positiveInput]
  · intro j hj p _
    simp [positiveInput, hj]

/-- Any satisfied term of the concrete positive input selects the first block and position. -/
example (i : Fin 2) (S : Finset (Fin 2)) (h : TermSat table positiveInput i S) :
    i = 0 ∧ S = {0} :=
  term_sat_unique (by decide) table_good h positive_term

/-- One fixed zero in each of the (x) and (y) arrays. -/
private def assignment : PartialAssign 2 where
  xa i p := if i = 0 ∧ p = 1 then some false else none
  ya i p := if i = 1 ∧ p = 0 then some false else none

/-- This assignment fixes two actual coordinates and still permits both specified outputs. -/
example : ∃ x y₀ y₁ : Input 2,
    assignment.Agrees x y₀ ∧ assignment.Agrees x y₁ ∧
      H table x y₀ = some false ∧ H table x y₁ = some true := by
  apply exists_completions_of_size_lt (by decide) table_good
  · constructor <;> intro i p <;> simp [assignment, apply_ite (· = some true)]
  · decide

/-- The concrete DNF requires all four bits in a worst-case certificate. -/
example : certificateComplexity (inputModel 2) (fDNF table) = 4 := by
  obtain ⟨hlo, _, hhi⟩ := dnf_certificate_bounds (n := 2) (by decide) table
  exact le_antisymm hhi hlo

/-- A test verifier reads the first description bit and compares it to the proposed answer.
The totalized function separately checks the actual partial-function values. -/
private def verifier : Verifier 2 where
  m := 1
  tree _ b := .ask (.inr ⟨0, by decide⟩) (.halt (!b)) (.halt b)

/-- The verifier accepts a constant description matching the claimed bit. -/
private theorem verifier_complete : VerifierComplete table verifier := by
  intro x y b _
  refine ⟨fun _ => b, ?_⟩
  cases b <;> simp [Verifier.accepts, verifier, verifyOracle,
    Qatlib.Concepts.QueryComplexity.DegreeMethod.BoolQueryTree.Run]

/-- For the actual two-block totalization, the all-zero certificate needs four bits. -/
example : zeroCertificateSize (fnModel 2) (Fn table verifier) = 4 :=
  zero_certificate_size_totalization (by decide) table_good verifier_complete

/-- The worst-case certificate size of this totalization is at least four. -/
example : 4 ≤ certificateComplexity (fnModel 2) (Fn table verifier) :=
  (totalization_certificate_lower_bound (by decide) table_good verifier_complete).1

end Tests.CertSepAmb26CertificateBounds
