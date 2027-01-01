/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DataLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One central qubit and two equal sets of distinct leaves

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- Leaf labels consist of a bank bit and an index within the bank. -/
def leaf (p : Bool × Fin r) : Fin (r+r+1) :=
  if p.1 then ⟨r + p.2.val + 1, by omega⟩ else ⟨p.2.val + 1, by omega⟩

/-- Exactly one distinct leaf accompanies the central site. -/
def sites (p : Bool × Fin r) : Finset (Fin (r+r+1)) := {0, leaf p}

/-- None of the leaf labels is the central site. -/
theorem leaf_ne (p : Bool × Fin r) : leaf p ≠ 0 := by
  unfold leaf
  split <;> intro h <;> have hx := congrArg Fin.val h <;> simp at hx

/-- The same pair of sites is never used for two distinct terms. -/
theorem leaf_injective (r : ℕ) : Function.Injective (leaf (r := r)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp [leaf] at he ⊢ <;> omega

/-- All noncentral sites occur, including the last site in either bank. -/
theorem leaf_cover (hj : j ≠ 0) : ∃ p : Bool × Fin r, leaf p = j := by
  have h₀ : j.val ≠ 0 := fun h => hj (Fin.ext h)
  by_cases hx : j.val ≤ r
  · refine ⟨(false, ⟨j.val-1, by omega⟩), Fin.ext ?_⟩
    simp [leaf]
    omega
  refine ⟨(true, ⟨j.val-r-1, by omega⟩), Fin.ext ?_⟩
  simp [leaf]
  omega

/-- All advertised supports have size two. -/
theorem support_size (p : Bool × Fin r) : (sites p).card = 2 := by
  simp [sites, Ne.symm (leaf_ne p)]

/-- The supports are pairwise distinct even as unordered sets. -/
theorem distinct_sites (r : ℕ) : Function.Injective (sites (r := r)) := by
  intro p q h
  have hh : leaf p ∈ sites q := by rw [← h]; simp [sites]
  simp only [sites, Finset.mem_insert, Finset.mem_singleton] at hh
  exact leaf_injective _ (hh.resolve_left (leaf_ne p))

/-- A faithful computational labelling for the full 2r+1 qubit register. -/
def register (r : ℕ) : Fin (2^(r+r+1)) ≃ (Fin (r+r+1) → Bool) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Fin (r+r+1) → Bool) = 2^(r+r+1) by simp)).symm

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
