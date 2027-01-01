/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Tensor
public import Qatlib.Papers.QAOACSP16.PredicateFour.Typicality.SourceTypicality
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two classical bits per qubit

The map from Pauli words to classical supports is injective.
It doubles the arity at most and does not increase the number
of terms incident on an individual site.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli

open Matrix Qatlib.Foundations.PureStateMath.QubitPauli
open PredicateFour.Typicality PredicateFour.CSPFamily

/-- The character corresponding to one Pauli symbol. -/
def block : Fin 4 → Finset Bool
  | 0 => ∅
  | 1 => {false}
  | 2 => Finset.univ
  | 3 => {true}

/-- All four characters occur exactly once. -/
theorem block_injective : Function.Injective block := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide +kernel)

/-- The empty character is reserved for the identity matrix. -/
theorem block_nonempty (a : Fin 4) : (block a).Nonempty ↔ a ≠ 0 := by
  fin_cases a <;> simp [block]

/-- Word expectation at a single site. -/
theorem site (a : Fin 4) (x : Bool → Bool) :
    star (ket (x false) (x true)) ⬝ᵥ pauliMatrix a *ᵥ ket (x false) (x true) =
      ↑(charFun (block a) x * (if a = 0 then 1 else radius)) := by
  fin_cases a
  · simpa [pauliMatrix,block,charFun] using ket_unit (x false) (x true)
  · simpa [pauliMatrix,block,charFun] using ket_X (x false) (x true)
  · simpa [pauliMatrix,block,charFun,Fintype.prod_bool,mul_comm] using ket_Y (x false) (x true)
  · simpa [pauliMatrix,block,charFun] using ket_Z (x false) (x true)

variable {V : Type} [Fintype V] (σ : V → Fin 4)

/-- Occupied physical qubits. -/
def sites := Finset.univ.filter fun i => σ i ≠ 0

/-- Classical support of a Pauli word. -/
def support := Finset.univ.filter fun p : V × Bool => p.2 ∈ block (σ p.1)

/-- Distinct Pauli words produce distinct monomials. -/
theorem injective : Function.Injective (support (V := V)) := by
  intro a b h
  funext v
  apply block_injective
  ext t
  simpa [support] using (show (v,t) ∈ support a ↔ (v,t) ∈ support b by rw [h])

/-- A nonidentity word gives a nonconstant monomial. -/
theorem nonempty (h : (sites σ).Nonempty) : (support σ).Nonempty := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨t,ht⟩ := (block_nonempty _).mpr (Finset.mem_filter.mp hv).2
  exact ⟨(v,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩

/-- Each active classical bit belongs to an occupied qubit. -/
theorem site_mem {p : V × Bool} (h : p ∈ support σ) : p.1 ∈ sites σ :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(block_nonempty _).mp ⟨p.2,(Finset.mem_filter.mp h).2⟩⟩

/-- At most twice as many classical bits as nonidentity symbols. -/
theorem width : (support σ).card ≤ 2 * (sites σ).card := by
  have h : support σ ⊆ sites σ ×ˢ Finset.univ := fun p hp =>
    Finset.mem_product.mpr ⟨site_mem σ hp,Finset.mem_univ _⟩
  exact (Finset.card_le_card h).trans_eq (by simp [Nat.mul_comm])

variable [DecidableEq V]

/-- Each nonidentity word has zero trace. -/
theorem traceless (h : (sites σ).Nonempty) : (word σ).trace = 0 := by
  obtain ⟨v,hv⟩ := h
  rw [word_trace]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  have h' := (Finset.mem_filter.mp hv).2
  generalize σ v = a at h' ⊢
  fin_cases a <;> simp_all [pauliMatrix]

/-- Exact tensor expectation of a Pauli word.
The coefficient has a factor of 1/√3 per occupied physical site. -/
theorem expectation (x : V × Bool → Bool) :
    star (state x) ⬝ᵥ word σ *ᵥ state x =
      ↑(charFun (support σ) x * radius ^ (sites σ).card) := by
  have he (v : V) := site (σ v) (fun t => x (v,t))
  rw [state,word,apply_tensor,inner_tensor]
  simp_rw [he]
  have hf : (∏ v, charFun (block (σ v)) (fun t => x (v,t))) =
      charFun (support σ) x := by
    rw [charFun,support,Finset.prod_filter,Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun,← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hp : (∏ v, if σ v = 0 then 1 else radius) = radius ^ (sites σ).card := by
    rw [sites,← Finset.prod_const,Finset.prod_filter]
    simp only [ite_not]
  rw [← Complex.ofReal_prod,Finset.prod_mul_distrib,hf,hp]

end Qatlib.Papers.QAOACSP16.MainResults.Pauli
