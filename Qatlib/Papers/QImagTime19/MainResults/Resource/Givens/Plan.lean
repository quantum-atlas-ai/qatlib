/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Factor
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.DomainInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Realizing a computed two-level list on the selected sites

For the circuit term of Eq. (36) of arXiv:1901.07653v3 the local
unitary matrix is given. The arithmetic constructs the actual list
of rotations and phases. The native implementation theorem then
realizes that list without adding work qubits. Selecting the internal
parameters of its native single-qubit gates is outside this count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open SiteOrder PhysicalGates LocalSupport Synthesis

variable {q N : ℕ}

/-- Native instructions for exactly the specified list of legal
two-level factors. The bound uses the actual list length. -/
theorem native (hq : 1 ≤ q) (ts : List (TwoLevelInstruction (Reg q)))
    (hleg : ∀ g ∈ ts, twoLevelLegal g) :
    ∃ gs : List (ReflectionGate q), Implements (twoLevelProgram ts) gs ∧
      gs.length ≤ 768 * (q+1)^3 * ts.length := by
  obtain ⟨gs, hg, hl, he⟩ := noWork_program_table_of_instruction_tables q (768*(q+1)^3)
    ts hleg (by
      intro g _ h
      obtain ⟨ps, hp, hlen, -, -, hr⟩ := known_two_level_no_work_local_implementation q hq g h
      exact ⟨ps, hp, hlen, hr⟩)
  exact ⟨gs, ⟨hg, matrix_of_run gs he⟩, hl⟩

/-- Read one environment block of the known physical matrix and
factor it in the compact binary order of the selected sites. The
address changes involve no real arithmetic in this model. -/
def plan (S : Finset (Fin N)) (V : Matrix (Reg N) (Reg N) ℂ) :
    DenseElimination.Run (List (TwoLevelInstruction (Reg S.card))) :=
  decompose (relabelGate (compact S) (LocalSolver.localTerm S V))

/-- Starting with the local matrix directly gives the same output
and cost. This identity avoids materializing the full register matrix. -/
theorem plan_lift (S : Finset (Fin N)) (U : Matrix (S → Bool) (S → Bool) ℂ) :
    plan S (lift (splitSites S) U) = decompose (relabelGate (compact S) U) := by
  rw [plan, LocalSolver.localTerm, LocalSolver.block_lift]

variable {S : Finset (Fin N)} {V : Matrix (Reg N) (Reg N) ℂ}

/-- The computed list implements the original operator on the whole
register, with exact length and a bound on its scalar arithmetic. -/
theorem plan_spec (hV : LocalUnitary (splitSites S) V) :
    let r := plan S V
    (∀ g ∈ r.value, twoLevelLegal g) ∧ lift (layout S) (twoLevelProgram r.value) = V ∧
      r.value.length = 2^S.card * (2^S.card+1) / 2 ∧ r.work ≤ 15 * 8^S.card := by
  obtain ⟨U, hu, rfl⟩ := hV
  rw [plan_lift]
  have h := decompose_spec ((relabelGate_mem_unitaryGroup (compact S) U).mpr hu)
  exact ⟨h.1, (congrArg (lift (layout S)) h.2.1).trans (lift_relabel S U), h.2.2⟩

private theorem under_budget {q : ℕ} {k : ℕ} (h : k = 2^q * (2^q+1) / 2) :
    768 * (q+1)^3 * k ≤ gateBudget q := by
  have hm : 2^q * (2^q+1) / 2 ≤ (2:ℕ)^q * 2^q := Nat.div_le_of_le_mul (by
    have hp : 0 < (2:ℕ)^q := Nat.pow_pos (by decide)
    nlinarith)
  rw [← mul_pow, show (2:ℕ)*2 = 4 from rfl] at hm
  exact Nat.mul_le_mul_left _ (h.trans_le hm)

/-- A single placed list witnesses the program of the computed
factors, the desired physical matrix, the support and the gate
budget. In the scalar-only case an existing wire carries the phase. -/
theorem realize (i : Fin N) (hV : LocalUnitary (splitSites S) V) :
    let ts := (plan S V).value
    ∃ gs : List (ReflectionGate N),
      Implements (lift (layout S) (twoLevelProgram ts)) gs ∧ Implements V gs ∧
      Inside (EmptySupport.physical i S) gs ∧ gs.length ≤ gateBudget S.card ∧
      (S.Nonempty → gs.length ≤ 768 * (S.card+1)^3 * ts.length) ∧
      (S = ∅ → gs.length = 1 ∧ cnots gs = 0) := by
  intro ts
  have h := plan_spec hV
  by_cases hs : S.Nonempty
  · obtain ⟨ps, hp, hl⟩ := native (Finset.card_pos.mpr hs) ts h.1
    obtain ⟨hg, hi, -, -⟩ := program_spec S hp.1
    have he : Implements (lift (layout S) (twoLevelProgram ts)) (ps.map (place S)) :=
      ⟨hg, (program_matrix S ps).trans (congrArg (lift (layout S)) hp.2)⟩
    have hb : (ps.map (place S)).length ≤ 768 * (S.card+1)^3 * ts.length :=
      (List.length_map _).trans_le hl
    rw [EmptySupport.physical, ite_eq_left hs]
    exact ⟨_, he, ⟨hg, he.2.trans h.2.1⟩, hi, hb.trans (under_budget h.2.2.1),
      fun _ => hb, fun h₀ => (hs.ne_empty h₀).elim⟩
  · obtain ⟨gs, hg, hi, hb, hz⟩ := EmptySupport.compile i hV
    exact ⟨gs, ⟨hg.1, hg.2.trans h.2.1.symm⟩, hg, hi, hb, fun h => (hs h).elim, hz⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
