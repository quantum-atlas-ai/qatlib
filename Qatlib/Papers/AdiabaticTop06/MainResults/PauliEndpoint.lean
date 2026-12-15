/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordTableauConstruction

@[expose] public section

/-!
# Pauli algebra for a plaquette and a crossing string

The plaquette operator and the dual string of [Hamma and Lidar][HammaLidar2008]
act by X and Z on their respective sets of physical edges. Their overlap determines their
commutation sign. A single crossing gives a zero anticommutator, while the equality printed
before Eq. (6) assigns the identity at a coincident plaquette and string endpoint.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AdiabaticTop06.MainResults

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs

/-- The phase-zero X word supported on the boundary edges of a plaquette. -/
def plaquetteWord {n : ℕ} (boundary : Finset (Fin n)) : PauliElem n :=
  ⟨fun edge => if edge ∈ boundary then .X else .I, 0⟩

/-- The phase-zero Z word on the edges crossed by a dual string, using its reduced support. -/
def crossingWord {n : ℕ} (crossed : Finset (Fin n)) : PauliElem n :=
  ⟨fun edge => if edge ∈ crossed then .Z else .I, 0⟩

/-- The binary symplectic pairing counts boundary edges crossed by the string, modulo two. -/
theorem pairing_eq_overlap {n : ℕ} (boundary crossed : Finset (Fin n)) :
    symplecticForm
      (symplecticX (plaquetteWord boundary).word, symplecticZ (plaquetteWord boundary).word)
      (symplecticX (crossingWord crossed).word, symplecticZ (crossingWord crossed).word)
      = ((boundary ∩ crossed).card : ZMod 2) := by
  rw [symplecticForm_eq_sum_site]
  calc
    _ = ∑ edge : Fin n, if edge ∈ boundary ∩ crossed then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro edge _
      by_cases hBoundary : edge ∈ boundary <;> by_cases hCrossed : edge ∈ crossed <;>
        simp [plaquetteWord, crossingWord, siteForm, siteX, siteZ, hBoundary, hCrossed]
    _ = ((boundary ∩ crossed).card : ZMod 2) := by
      have hFilter : Finset.univ.filter (fun edge : Fin n => edge ∈ boundary ∩ crossed) =
          boundary ∩ crossed := by
        ext edge
        simp
      rw [← Finset.sum_filter, hFilter]
      simp

/-- Exchanging the physical plaquette and string operators gives the sign of their overlap. -/
theorem plaquette_crossing_mul {n : ℕ} (boundary crossed : Finset (Fin n)) :
    op (plaquetteWord boundary) * op (crossingWord crossed) =
      (-1 : ℂ) ^ (boundary ∩ crossed).card •
        (op (crossingWord crossed) * op (plaquetteWord boundary)) := by
  rw [op_mul_comm_symplectic, pairing_eq_overlap, ZMod.val_natCast, neg_one_pow_mod_two]

/-- An even number of crossed boundary edges gives commuting physical operators. -/
theorem commute_of_overlap_even {n : ℕ} (boundary crossed : Finset (Fin n))
    (even : Even (boundary ∩ crossed).card) :
    op (plaquetteWord boundary) * op (crossingWord crossed) =
      op (crossingWord crossed) * op (plaquetteWord boundary) := by
  obtain ⟨k, hk⟩ := even
  rw [plaquette_crossing_mul, hk, pow_add]
  have hs : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [hs, one_smul]

/-- An odd number of crossed boundary edges gives a zero physical anticommutator. -/
theorem anticommute_of_overlap_odd {n : ℕ} (boundary crossed : Finset (Fin n))
    (odd : Odd (boundary ∩ crossed).card) :
    op (plaquetteWord boundary) * op (crossingWord crossed) +
      op (crossingWord crossed) * op (plaquetteWord boundary) = 0 := by
  obtain ⟨k, hk⟩ := odd
  rw [plaquette_crossing_mul, hk, pow_succ, pow_mul]
  simp

/-- At a one-edge crossing the anticommutator is zero, so the printed endpoint identity fails. -/
theorem endpoint_refutes_printed_identity {n : ℕ} (boundary crossed : Finset (Fin n))
    (endpoint : (boundary ∩ crossed).card = 1) :
    op (plaquetteWord boundary) * op (crossingWord crossed) +
      op (crossingWord crossed) * op (plaquetteWord boundary) ≠
        (1 : Matrix (Reg n) (Reg n) ℂ) := by
  have odd : Odd (boundary ∩ crossed).card := ⟨0, by simpa using endpoint⟩
  rw [anticommute_of_overlap_odd boundary crossed odd]
  exact zero_ne_one

end Qatlib.Papers.AdiabaticTop06.MainResults
