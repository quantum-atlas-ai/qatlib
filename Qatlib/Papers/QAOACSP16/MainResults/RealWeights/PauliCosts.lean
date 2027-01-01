/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.HighProbability

@[expose] public section

/-!
# Cost and output of the real-weight Pauli procedure

The 2n-bit circuit operates on the auxiliary classical encoding.
Its selected output prescribes a tensor product of normalized
one-qubit kets on the original n qubits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian

open Grid Pauli
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [Fintype V] [DecidableEq V] {m k : ℕ} (H : Hamiltonian V m)

/-- For every integer record, certify circuit size, the number of
integer comparisons, and normalization of the returned product state.
The two-index score scan is performed on the classical computer. -/
theorem resources (hw : ∀ i, (sites (H.symbol i)).card ≤ k) (d : ℕ) (a B : ℝ) :
    let v := Pauli.floor k a
    let N := Budget.cells (2*k) d B v
    let r := Budget.shots (2*k) d B v
    let hr := Budget.shots_pos (2*k) d B v
    ∀ z : Fin m → Fin (N+1),
      (∑ _ : Fin r, GateCount (H.terms.word (2*k) d B v z)) ≤
        r*(4*Fintype.card V + m*(4*k-1)) ∧
      (∀ y : Fin r → V × Bool → Bool,
        (Quadratic.tournament H.pattern k H.terms.support hr z y).2.2 + 1 = r ∧
        let x := H.terms.result H.pattern k hr z y
        star (state x) ⬝ᵥ state x = 1) := by
  intro v N r hr z
  have hs := (H.terms.word_spec (H.arity hw) d B v z).2.2.1
  constructor
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    refine Nat.mul_le_mul_left _ (hs.trans_eq ?_)
    rw [Fintype.card_prod,Fintype.card_bool,← Nat.mul_assoc 2 2,
      Nat.mul_comm (Fintype.card V) 2,← Nat.mul_assoc]
  · intro y
    exact ⟨Quadratic.budget _ _ _ _ _ _,state_unit _⟩

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian
