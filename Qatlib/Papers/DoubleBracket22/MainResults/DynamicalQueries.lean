/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DoubleBracket22.MainResults.GciQueries

@[expose] public section

/-!
# Query counts for dynamical diagonal associations

[Gluza, Section 1.7](https://arxiv.org/pdf/2206.11772v4) uses
pinching factors interlaced with phase flips in the current group
commutator frame. A finite word exposes the signed input-evolution
queries and gives the exponential count of the unreduced expansion.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.HamiltonianQuery
open Qatlib.Papers.DoubleBracket22.MainResults
open Qatlib.Papers.DoubleBracket22.MainResults.Model

namespace Qatlib.Papers.DoubleBracket22.MainResults

variable {D I : ℕ}

/-- Use the current frame, one input-Hamiltonian query, and the inverse frame. -/
def gciFrameEvolution (V : GciProgram D) (t : ℝ) : GciProgram D :=
  V ++ [.evolve t] ++ adjointGciProgram V

/-- One physical unitary-mixing factor applies a phase flip before and its adjoint after
the framed evolution under the input Hamiltonian. -/
def gciPinchingFactor (V : GciProgram D) (Q : Mat D) (t : ℝ) : GciProgram D :=
  [.gate Q] ++ gciFrameEvolution V t ++ [.gate Qᴴ]

/-- The finite Eq. (53) pinching word in the current frame, for prescribed phase flips. -/
noncomputable def gciPinchingWord (V : GciProgram D) (flips : Fin I → Mat D) (t : ℝ) :
    GciProgram D :=
  (List.finRange I).flatMap fun i => gciPinchingFactor V (flips i) (t / (I : ℝ))

/-- Expand each source dynamical diagonal iteration into its finite group commutator word.
Both backward subwords are physically reversed and adjointed. The phase-flip list may
depend on the recursion step. -/
noncomputable def dynamicGciProgram (flips : ℕ → Fin I → Mat D) (s : ℕ → ℝ) :
    ℕ → GciProgram D
  | 0 => []
  | k + 1 =>
    let V := dynamicGciProgram flips s k
    let t := -Real.sqrt (s k)
    let J := gciFrameEvolution V t
    let P := gciPinchingWord V (flips k) t
    adjointGciProgram J ++ adjointGciProgram P ++ J ++ P ++ V

/-- The frame query uses two copies of the old query count plus one. -/
theorem gci_frame_query_count (V : GciProgram D) (t : ℝ) :
    HamiltonianQueryCount (gciFrameEvolution V t) = 2 * HamiltonianQueryCount V + 1 := by
  simp only [gciFrameEvolution, hamiltonianQueryCount_append,
    adjointGciProgram_queryCount, HamiltonianQueryCount]
  omega

/-- The explicit phase flips cost no input-Hamiltonian calls. -/
theorem gci_pinching_factor_query_count (V : GciProgram D) (Q : Mat D) (t : ℝ) :
    HamiltonianQueryCount (gciPinchingFactor V Q t) = 2 * HamiltonianQueryCount V + 1 := by
  simp only [gciPinchingFactor, hamiltonianQueryCount_append,
    HamiltonianQueryCount, gci_frame_query_count, Nat.zero_add, Nat.add_zero]

/-- Every actual Eq. (53) factor contributes the same input query cost. -/
theorem gci_pinching_word_query_count (V : GciProgram D) (flips : Fin I → Mat D) (t : ℝ) :
    HamiltonianQueryCount (gciPinchingWord V flips t) = I * (2 * HamiltonianQueryCount V + 1) := by
  have h (xs : List (Fin I)) :
      HamiltonianQueryCount (xs.flatMap fun i => gciPinchingFactor V (flips i) (t / (I : ℝ))) =
        xs.length * (2 * HamiltonianQueryCount V + 1) := by
    induction xs with
    | nil => simp [HamiltonianQueryCount]
    | cons i xs ih =>
      simp only [List.flatMap_cons, hamiltonianQueryCount_append, gci_pinching_factor_query_count,
        ih, List.length_cons, Nat.add_mul, one_mul]
      omega
  simpa only [gciPinchingWord, List.length_finRange] using h (List.finRange I)

/-- The actual recursion, with complete adjoint subwords and the frame kept explicit,
satisfies a closed query recurrence. -/
theorem dynamic_gci_query_recurrence (flips : ℕ → Fin I → Mat D) (s : ℕ → ℝ) (k : ℕ) :
    2 * HamiltonianQueryCount (dynamicGciProgram flips s (k + 1)) + 1 =
      (4 * I + 5) * (2 * HamiltonianQueryCount (dynamicGciProgram flips s k) + 1) := by
  simp only [dynamicGciProgram, hamiltonianQueryCount_append, adjointGciProgram_queryCount,
    gci_frame_query_count, gci_pinching_word_query_count]
  ring

/-- The resulting finite query word has a geometric count of base O(I), as in Eq. (57). -/
theorem dynamic_gci_query_bound (flips : ℕ → Fin I → Mat D) (s : ℕ → ℝ) (K : ℕ) :
    2 * HamiltonianQueryCount (dynamicGciProgram flips s K) + 1 = (4 * I + 5) ^ K ∧
      HamiltonianQueryCount (dynamicGciProgram flips s K) ≤ (4 * I + 5) ^ K := by
  have h (k : ℕ) :
    2 * HamiltonianQueryCount (dynamicGciProgram flips s k) + 1 = (4 * I + 5) ^ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [dynamic_gci_query_recurrence, ih, pow_succ, Nat.mul_comm]
  have hK := h K
  exact ⟨hK, by omega⟩

/-- Concatenation multiplies the matrices in the circuit's state-application order. -/
private theorem dynamic_query_matrix_append (H : Mat D) (left right : GciProgram D) :
    gciQueryMatrix H (left ++ right) = gciQueryMatrix H right * gciQueryMatrix H left := by
  induction left with
  | nil => simp [gciQueryMatrix]
  | cons step rest ih =>
    cases step <;> simp only [List.cons_append, gciQueryMatrix, ih, Matrix.mul_assoc]

/-- Signed reversal of the actual Hamiltonian-query word is its matrix adjoint. -/
private theorem dynamic_adjoint_matrix (H : Mat D) (hH : H.IsHermitian) (program : GciProgram D) :
    gciQueryMatrix H (adjointGciProgram program) = (gciQueryMatrix H program)ᴴ := by
  have hneg (t : ℝ) : HamiltonianEvolution H (-t) = (HamiltonianEvolution H t)ᴴ := by
    simp only [HamiltonianEvolution, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq,
      RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
      neg_neg, mul_neg, neg_mul]
  induction program with
  | nil => simp [adjointGciProgram, gciQueryMatrix]
  | cons step rest ih =>
    rw [adjointGciProgram, List.reverse_cons, List.map_append, dynamic_query_matrix_append]
    change gciQueryMatrix H [adjointGciStep step] * gciQueryMatrix H (adjointGciProgram rest) = _
    rw [ih]
    cases step <;> simp only [adjointGciStep, gciQueryMatrix, one_mul, Matrix.conjTranspose_mul, hneg]

/-- The individual actual Eq. (53) factor has the source framed-matrix semantics of Eq. (55). -/
theorem gci_pinching_factor_matrix (H : Mat D) (hH : H.IsHermitian)
    (V : GciProgram D) (Q : Mat D) (t : ℝ) :
    let U := gciQueryMatrix H V
    gciQueryMatrix H (gciPinchingFactor V Q t) =
      Qᴴ * Uᴴ * HamiltonianEvolution H t * U * Q := by
  simp only [gciPinchingFactor, gciFrameEvolution, dynamic_query_matrix_append,
    dynamic_adjoint_matrix H hH, gciQueryMatrix, one_mul, Matrix.mul_assoc]

end Qatlib.Papers.DoubleBracket22.MainResults
