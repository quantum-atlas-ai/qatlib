/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.EntryNorm
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the two possible scale conventions at the end of Section 5

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m : ℕ} {A B C : Operator D} {M γ : ℝ}


namespace HermitianParts

variable [NeZero D]

/-- Largest entry magnitude, independently of the numbering of the slots. -/
def peak (A : Operator D) : ℝ :=
  (Finset.univ : Finset (Fin D × Fin D)).sup' Finset.univ_nonempty
    (fun z => ‖A z.1 z.2‖)

/-- Every matrix entry is covered by its peak. -/
theorem le_peak (A : Operator D) (i j : Fin D) : ‖A i j‖ ≤ peak A :=
  Finset.le_sup' (fun z : Fin D × Fin D => ‖A z.1 z.2‖) (Finset.mem_univ (i,j))

/-- An attained absolute value is nonnegative, also for the zero operator. -/
theorem peak_nonneg (A : Operator D) : 0 ≤ peak A :=
  (norm_nonneg _).trans (le_peak A 0 0)

/-- Every peak is a lower bound on the Euclidean operator norm. -/
theorem peak_le (A : Operator D) : peak A ≤ ‖A‖ :=
  Finset.sup'_le _ _ (fun z _ => SparseLists.entry A z.1 z.2)

/-- Sparse matrices have comparable entry and operator bounds. -/
theorem peak_pair (h : Sparse d A) : peak A ≤ ‖A‖ ∧ ‖A‖ ≤ d * peak A :=
  ⟨peak_le A,TwoSides.schur h (peak_nonneg A) (le_peak A)⟩

/-- The sum using entry maxima, kept distinct from the operator sum in Equation (12). -/
def entrySize (S : Spec D m) := cost (peak S.ham) (fun i => peak (S.jump i))

/-- Replacing norms by peak entries can only decrease the aggregate size. -/
theorem entrySize_le (S : Spec D m) : entrySize S ≤ S.size :=
  cost_mono (J':=fun i => ‖S.jump i‖) (peak_le S.ham)
    (fun _ => peak_nonneg _) (fun _ => peak_le _)

/-- The jump contribution is squared, hence the factor d² on the reverse comparison. -/
theorem size_pair {S : Spec D m} (hd : 0 < d) (h : Promised d S) :
    entrySize S ≤ S.size ∧ S.size ≤ (d:ℝ)^2 * entrySize S := by
  refine ⟨entrySize_le S,?_⟩
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd₂ : (d:ℝ) ≤ (d:ℝ)^2 := le_self_pow₀ hd' (by decide)
  have hh := (peak_pair h.1).2.trans (mul_le_mul_of_nonneg_right hd₂ (peak_nonneg S.ham))
  rw [Spec.size,entrySize,cost,mul_add,Finset.mul_sum]
  exact add_le_add hh (Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (peak_pair (h.2 i)).2 2).trans_eq (mul_pow _ _ _))

end HermitianParts

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
