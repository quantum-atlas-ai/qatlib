/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Strings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The two-layer distribution as a uniform approximation over all events
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- On a nonempty register the comparison law assigns half of its mass
to the all-ones string and half uniformly to its single-bit flips. -/
def target (n : ℕ) (z : Fin n → Bool) : ℝ :=
  if hammingWeight z=n then 1/2 else if hammingWeight z=n-1 then 1/(2*(n:ℝ)) else 0

/-- Residual mass as a function only of the weight. -/
def discrepancy (n w : ℕ) (T : ℝ) :=
  if w=n then |layer n n T-1/2| else
    if w=n-1 then |layer n (n-1) T-1/2| else layer n w T

/-- Lift the single-string absolute deviation to the full mass of its layer. -/
theorem string_error (hn : 1 ≤ n) (z : Fin n → Bool) (T : ℝ) :
    (Nat.choose n (hammingWeight z):ℝ)*|Slow.mass n T 1 z-target n z| =
      discrepancy n (hammingWeight z) T := by
  have hm := equal_strings z T
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [target,discrepancy,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose n _)),
    ← abs_mul,mul_sub,hm]
  by_cases h : hammingWeight z=n
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h]
  by_cases k : hammingWeight z=n-1
  · rw [ite_eq_left k,ite_eq_left k,k,Nat.choose_symm hn,Nat.choose_one_right,
      show (n:ℝ)*(1/(2*n))=1/2 by field_simp]
  rw [ite_eq_right k,ite_eq_right k,mul_zero,sub_zero,abs_of_nonneg]
  exact hm ▸ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Normalization of the proposed physical law, including the small case n=1. -/
theorem target_total (hn : 1 ≤ n) : ∑ z, target n z = 1 := by
  let f (i : Fin (n+1)) : ℝ :=
    if i=Fin.last n then 1/2 else if i=penult n then 1/(2*(n:ℝ)) else 0
  have he (z : Fin n → Bool) : target n z = f (WeightSector.index z) := by
    simp only [target,f,Fin.ext_iff,WeightSector.index,Fin.val_last,penult]
  have hm : Fin.last n ≠ penult n := by
    rw [Ne,Fin.ext_iff]
    simp only [Fin.val_last,penult]
    omega
  have h (i : Fin (n+1)) : (Nat.choose n i.val:ℝ)*f i =
      (if i=Fin.last n then (1:ℝ)/2 else 0)+(if i=penult n then (1:ℝ)/2 else 0) := by
    by_cases hi : i=Fin.last n
    · subst i
      simp [f,hm]
    by_cases hj : i=penult n
    · subst i
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      simp [f,hi]
      rw [show (penult n).val=n-1 from rfl,Nat.choose_symm hn,Nat.choose_one_right]
      field_simp
    simp [f,hi,hj]
  simp only [he,WeightSector.grouped,h,sum_add_distrib,sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]
  norm_num

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
