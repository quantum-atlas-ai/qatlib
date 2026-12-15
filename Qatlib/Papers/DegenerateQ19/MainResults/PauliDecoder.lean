/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.OrderedSearch
public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.LogicalOps.BinarySymplectic

@[expose] public section

/-!
# Stabilizer syndrome decoding by binary OSD

[DegenerateQ19], Section 3.2, uses the two binary coordinates of each
Pauli label, with the coordinates swapped in each parity-check row.
The weight for the candidate search counts a qubit once when either
coordinate is nonzero.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.ErrorCorrection.LogicalOps.BinarySymplectic (PauliVec omega)

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {n : ℕ} {R : Type*}

/-- Interleave each qubit's X and Z coordinates. -/
def pauliBits (v : PauliVec n) : Bits (Fin n × Bool) :=
  fun p => if p.2 then v.2 p.1 else v.1 p.1

/-- Read the two binary coordinates at each qubit back into a Pauli label. -/
def pauliOfBits (x : Bits (Fin n × Bool)) : PauliVec n :=
  (fun i => x (i, false), fun i => x (i, true))

/-- Encoding and decoding preserve every interleaved binary coordinate. -/
theorem pauli_bits_roundtrip (x : Bits (Fin n × Bool)) : pauliBits (pauliOfBits x) = x := by
  funext p
  rcases p with ⟨i, b⟩
  cases b <;> rfl

/-- Count the sites on which the Pauli label acts nontrivially. -/
def symplecticWeight (v : PauliVec n) : ℕ :=
  (Finset.univ.filter fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0).card

/-- Swapping the paired bits in each check row implements the symplectic form. -/
def pauliCheck (checks : R → PauliVec n) : Matrix R (Fin n × Bool) (ZMod 2) :=
  fun r p => if p.2 then (checks r).1 p.1 else (checks r).2 p.1

/-- The binary syndrome at each row is the Pauli commutator exponent
of that check against the error label. -/
theorem pauli_check_syndrome (checks : R → PauliVec n) (x : Bits (Fin n × Bool)) (r : R) :
    (pauliCheck checks).mulVec x r = omega (checks r) (pauliOfBits x) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  unfold omega
  apply Finset.sum_congr rfl
  intro i _
  simp [pauliCheck, pauliOfBits]

/-- The qOSD post-processor applies binary OSD-w with the paired-site weight
and interprets the selected correction as a Pauli label. -/
noncomputable def pauliSyndromeDecode (checks : R → PauliVec n) (order : List (Fin n × Bool))
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range (pauliCheck checks).mulVec)
    (w : ℕ) (hard : PauliVec n) : PauliVec n :=
  pauliOfBits (orderedSyndromeDecode (pauliCheck checks) order horder s hs w
    (pauliBits hard) (symplecticWeight ∘ pauliOfBits))

/-- The Pauli correction realizes the given stabilizer syndrome and
has least symplectic weight among the candidates searched by qOSD. -/
theorem pauli_syndrome_decode_spec (checks : R → PauliVec n) (order : List (Fin n × Bool))
    (horder : ∀ i, i ∈ order) (s : Bits R) (hs : s ∈ Set.range (pauliCheck checks).mulVec)
    (w : ℕ) (hard : PauliVec n) :
    (∀ r, omega (checks r) (pauliSyndromeDecode checks order horder s hs w hard) = s r) ∧
      ∀ a, symplecticWeight (pauliSyndromeDecode checks order horder s hs w hard) ≤
        symplecticWeight
          (pauliOfBits (osdCandidate (pauliCheck checks) order horder s hs w (pauliBits hard) a)) := by
  have h := ordered_syndrome_decode_spec (pauliCheck checks) order horder s hs w (pauliBits hard)
    (symplecticWeight ∘ pauliOfBits)
  constructor
  · intro r
    rw [pauliSyndromeDecode, ← pauli_check_syndrome, h.1]
  · exact h.2

end Qatlib.Papers.DegenerateQ19.MainResults
