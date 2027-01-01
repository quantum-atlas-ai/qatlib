/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Optimal
public import Qatlib.Papers.OrderedSearch06.OracleSymmetry

@[expose] public section

/-!
# Exact algorithms in the unrestricted form of equations (6) and (7)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open Qatlib.Papers.OrderedSearch06.OracleSymmetry
open Qatlib.Concepts.OrderedOracle
open Qatlib.Papers.OrderedInsert99.MainResults

/-- Equation (6) with the paper's integer function and the promise that
the unknown position is in the first half of the doubled register. -/
def paperOracle (j : Fin n) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.diagonal (fun i => (paperG n j.val i.val : ℂ))

/-- The two phase sign conventions agree on the promised thresholds. -/
theorem paper_phase [NeZero n] (j : Fin n) :
    paperOracle j = oracle (halfLabel (NeZero.pos n)) polarity j := by
  unfold paperOracle oracle
  congr 1
  funext i
  rw [paperG_piecewise n (NeZero.pos n) _ _ (by omega) (by omega) (by omega) (by omega)]
  by_cases h : i.val < n
  ·
    simp [polarity,h,sign,halfLabel,Nat.mod_eq_of_lt h,
      paperF,Fin.lt_def,apply_ite (Int.cast : ℤ → ℂ)]
  · have ht : ¬ (i.val:ℤ) < n := by omega
    have hv : i.val % n = i.val-n :=
      (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    simp only [ite_eq_right ht,polarity,ite_eq_right h,sign,halfLabel,hv,
      paperF,Fin.lt_def]
    split <;> split <;> first | omega | norm_num

/-- The word constructor specifies only the order of queries and gates.
Unitarity of the occurring gates puts no translation condition on them. -/
theorem word_valid (U : ℕ → Matrix (Fin (2*n)) (Fin (2*n)) ℂ) :
    IsUnitaryCircuit (tiInvariantQueryWord n k U) ↔
    ∀ t ∈ Icc 1 k, U t ∈ Matrix.unitaryGroup (Fin (2*n)) ℂ := by
  refine ⟨?_,ti_invariant_word_unitary n k U⟩
  intro h t ht
  apply h
  obtain ⟨hu,hl⟩ := mem_Icc.mp ht
  exact List.mem_flatMap.mpr ⟨t-1,List.mem_range.mpr (by omega),
    by simp [show t-1+1=t by omega]⟩

/-- Equation (7) and its original orthogonal-output criterion. The
initial state is arbitrary and no gate is required to commute with shifts. -/
def EquationSeven (n k : ℕ) : Prop :=
  ∃ (ψ : QState (Fin (2*n))) (U : ℕ → Matrix (Fin (2*n)) (Fin (2*n)) ℂ),
    Normalized ψ ∧ (∀ t ∈ Icc 1 k, U t ∈ Matrix.unitaryGroup (Fin (2*n)) ℂ) ∧
    Exact (fun j : Fin n => Run (paperOracle j) (tiInvariantQueryWord n k U) ψ)

variable [NeZero n]

/-- The unrestricted equation (7) implies feasibility in the smaller
real symmetric SDP with the two specified endpoints. -/
theorem of_seven (h : EquationSeven n k) : PaperSDP n k := by
  obtain ⟨ψ,U,hp,hu,he⟩ := h
  simp only [paper_phase] at he
  exact of_orthogonal _ polarity_norm ((word_valid U).mpr hu) hp
    (ti_invariant_word_counts n k U).1.le he

/-- A feasible SDP supplies a single preparation and a sequence of k
unitaries whose outputs pass the original inner-product test. -/
theorem to_seven (h : PaperSDP n k) : EquationSeven n k := by
  obtain ⟨p,hu,_,_,hm⟩ := laurent_exact_insertion n k (Recursion.characterization.mp h)
  rw [tiPolynomialPreparedWord,isUnitaryCircuit_gate] at hu
  refine ⟨_,paperTransitionFamily n p,normalized_applyGate hu.1 (normalized_ket 0),
    (word_valid _).mp (by rw [invariantWord_eq_queryWord];exact hu.2),?_⟩
  simp only [invariantWord_eq_queryWord,paper_phase]
  refine exact_readout (oracle_unitary _ polarity_norm) (gap_separated n) hu.2
    (normalized_applyGate hu.1 (normalized_ket 0)) ?_
  intro j
  rw [doubled,Insertion.same_oracle,Insertion.same_event,sub_zero]
  exact (hm (Insertion.shift j)).ge

/-- In the exact model, requiring a translation-invariant solution
preserves the feasible query budgets for every positive list size. -/
theorem symmetry_complete :
    EquationSeven n k ↔ PaperInvariantAlgorithm n k :=
  (show EquationSeven n k ↔ PaperSDP n k from ⟨of_seven,to_seven⟩).trans
    (invariant_algorithm_iff_paper_sdp n k).symm

/-- The global classification for the original orthogonality model.
The four-query result is an extension of the source's adjacent tests. -/
theorem sizes (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    EquationSeven n k ↔ n ≤ tableBaseN k :=
  symmetry_complete.trans (invariant_iff hk)

end Qatlib.Papers.OrderedSearch06.MainResults.General
