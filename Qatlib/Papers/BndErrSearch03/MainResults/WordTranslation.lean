/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.BitOracle
public import Qatlib.Papers.BndErrSearch03.MainResults.RouteTransport
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.AcceptancePolynomial

@[expose] public section

/-!
# From a matrix query algorithm to an acceptance polynomial

We use the polynomial method cited by [HoyerMoscaDeWolf2003, p. 8].
The translation swaps workspace order to match the library oracle
and preserves the circuit's exact query count and full linear action.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath Matrix

variable {L R : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]

omit [Fintype R] [Fintype L] in
/-- Reorder the standard oracle to put the address and response first. -/
theorem oracle_swap (x : L → Bool) :
    reindex (Equiv.prodComm R (L × Bool)) (Equiv.prodComm R (L × Bool)) (oracle x) =
      TensorGate (BitOracleOn x) (1 : Gate R) := by
  ext ⟨⟨i,b⟩,r⟩ ⟨⟨j,c⟩,s⟩
  simp only [reindex_apply, submatrix_apply, oracle, bitQuery,
    tensorGate_apply, BitOracleOn, BitFlip, permMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = s <;> simp [h]

/-- An ordinary library query word for the same operator on the reordered
workspace. It acts identically on all initial states, with the same number
of queries and only unitary fixed gates. -/
theorem Queries.word {q : ℕ} {U : (L → Bool) → Gate (R × L × Bool)} (h : Queries L R q U) :
    let e := Equiv.prodComm R (L × Bool)
    ∃ C : Circuit (PolynomialWorkspace L R), IsUnitaryCircuit C ∧ QueryCount C = q ∧
      ∀ x ψ, Run (TensorGate (BitOracleOn x) (1 : Gate R)) C ψ =
        ApplyGate (reindex e e (U x)) ψ := by
  let e := Equiv.prodComm R (L × Bool)
  induction h with
  | free A ha =>
    exact ⟨[.gate (reindex e e A)],
      (isUnitaryCircuit_gate _ _).mpr ⟨rename_unitary e ha, isUnitaryCircuit_nil⟩, rfl, fun _ _ => rfl⟩
  | read =>
    refine ⟨[.query], by simp, rfl, fun x ψ => ?_⟩
    rw [oracle_swap]
    rfl
  | mul _ _ ih ik =>
    obtain ⟨C,hu,hq,he⟩ := ih
    obtain ⟨D,hv,hk,hd⟩ := ik
    refine ⟨D ++ C, (isUnitaryCircuit_append _ _).mpr ⟨hv,hu⟩, ?_, fun x ψ => ?_⟩
    · rw [queryCount_append, hk, hq, Nat.add_comm]
    simp only [run_append, he, hd, rename_mul, applyGate_mul]

/-- The Boolean acceptance probability for any output event of a standard
query algorithm is represented by a real multilinear polynomial of
total degree at most twice the query count. -/
theorem Queries.polynomial {q : ℕ} {U : (L → Bool) → Gate (R × L × Bool)}
    (h : Queries L R q U) (seed : R × L × Bool) (b : R × L × Bool → Bool) :
    ∃ p : MvPolynomial L ℝ, p.totalDegree ≤ 2*q ∧
      (∀ d, p.coeff d ≠ 0 → ∀ i, d i ≤ 1) ∧
      ∀ x : L → Bool, MvPolynomial.eval (boolValue x) p = mass (fun z => U x z seed) b := by
  let e := Equiv.prodComm R (L × Bool)
  let E := Finset.univ.filter fun z => b (e.symm z)
  obtain ⟨C,_,hq,he⟩ := h.word
  obtain ⟨hd,hm,heval⟩ := acceptance_boolean_multilinearization_preserves_run C (Ket (e seed)) E
  rw [hq] at hd
  refine ⟨_,hd,hm,fun x => ?_⟩
  unfold boolValue
  rw [heval x, he]
  have hc : ApplyGate (reindex e e (U x)) (Ket (e seed)) =
      fun z => U x (e.symm z) seed := by
    funext z
    rw [applyGate_eq_mulVec_ket, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  change MeasureProb (ApplyGate (reindex e e (U x)) (Ket (e seed))) E = _
  rw [hc]
  have hb := mass_measure (fun z => U x (e.symm z) seed) (fun z => b (e.symm z))
  refine hb.symm.trans ?_
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

end Qatlib.Papers.BndErrSearch03.MainResults.Search
