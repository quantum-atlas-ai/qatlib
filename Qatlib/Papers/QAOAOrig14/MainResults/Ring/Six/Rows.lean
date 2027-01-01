/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Cells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The invariant five-dimensional subspace

Each coordinate stores the common amplitude on one class, with
its actual multiplicity. The weighted adjacency of single-bit
transitions represents the full six-site mixer on this subspace.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- Amplitudes per string, indexed by class. -/
abbrev Row := Fin 5 → ℂ

/-- Embed the five amplitudes into the original register. -/
def expand (v : Row) (x : Bits) := v (cell x)

/-- Action of the single-flip adjacency matrix on the five amplitudes. -/
def adjacency (v : Row) : Row :=
  ![2*v 0+2*v 1+2*v 2, 2*v 0+2*v 2+2*v 3, v 0+v 1+2*v 2+v 3+v 4,
    2*v 1+2*v 2+2*v 3, 6*v 2]

private theorem adjacency_eq (v : Row) (i : Fin 5) :
    adjacency v i = ∑ j, (count i j:ℂ) * v j := by
  fin_cases i <;> norm_num [adjacency,count,Fin.sum_univ_succ] <;> ring

/-- The physical mixer acts by the displayed small matrix on
every lifted state, with no normalization change. -/
theorem mixer_expand (v : Row) :
    mixer (Fin 6) *ᵥ expand v = expand (adjacency v) := by
  funext x
  have he (i : Fin 6) : (bitX i *ᵥ expand v) x = v (cell (toggle i x)) := by
    simp [bitX,Matrix.mulVec,dotProduct,expand]
  rw [mixer,Matrix.sum_mulVec,Finset.sum_apply]
  simp only [he]
  change _ = adjacency v (cell x)
  rw [adjacency_eq]
  simp only [← cell_neighbors,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 5)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Projection onto the uniform eigenvector with eigenvalue 6. -/
def uniform (v : Row) : Row :=
  fun _ => (3*v 0 + 3*v 1 + 6*v 2 + 3*v 3 + v 4) / 16

/-- Component in the eigenvalue 2 subspace. -/
def positive (v : Row) : Row := fun i => (adjacency v i + 2*v i - 8*uniform v i)/4

/-- Component in the eigenvalue −2 subspace. -/
def negative (v : Row) : Row := fun i => v i - uniform v i - positive v i

/-- The three components reconstruct the full register state. -/
theorem split_expand (v : Row) :
    expand v = expand (uniform v) + expand (positive v) + expand (negative v) := by
  funext x
  simp only [expand,Pi.add_apply,negative]
  ring

/-- Eigenvalue 6 on the uniform component. -/
theorem uniform_eigen (v : Row) :
    mixer (Fin 6) *ᵥ expand (uniform v) = (6:ℂ) • expand (uniform v) := by
  rw [mixer_expand]
  funext x
  simp only [expand,Pi.smul_apply,smul_eq_mul]
  generalize cell x = i
  fin_cases i <;> simp [adjacency,uniform] <;> ring

/-- Eigenvalue 2 on the second component. -/
theorem positive_eigen (v : Row) :
    mixer (Fin 6) *ᵥ expand (positive v) = (2:ℂ) • expand (positive v) := by
  rw [mixer_expand]
  funext x
  simp only [expand,Pi.smul_apply,smul_eq_mul]
  generalize cell x = i
  fin_cases i <;> simp [adjacency,uniform,positive] <;> ring

/-- Eigenvalue −2 on the final component. -/
theorem negative_eigen (v : Row) :
    mixer (Fin 6) *ᵥ expand (negative v) = (-2:ℂ) • expand (negative v) := by
  rw [mixer_expand]
  funext x
  simp only [expand,Pi.smul_apply,smul_eq_mul]
  generalize cell x = i
  fin_cases i <;> simp [adjacency,uniform,positive,negative] <;> ring

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
