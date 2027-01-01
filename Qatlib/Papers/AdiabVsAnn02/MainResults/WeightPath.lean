/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightDriver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual invariant subspace for symmetric costs

The same rectangular embedding intertwines both the driver and
the cost throughout the physical path. In particular it gives
the cubic and spike reductions for their respective fields.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector

open Annealing Matrix
variable {n : ℕ}

/-- Full computational-basis cost matrix. -/
def diagonalCost (n : ℕ) (F : ℕ → ℝ) :=
  diagonal (fun z : Bits n => F (hammingWeight z))

/-- Linear interpolation acting on all 2ⁿ bit strings. -/
def full (n : ℕ) (F : ℕ → ℝ) (d s : ℝ) :=
  (1-s) • (d • driver n)+s • diagonalCost n F

/-- The corresponding spin-sector matrix. -/
def reduced (n : ℕ) (F : ℕ → ℝ) (d s : ℝ) :=
  (1-s) • (d • unitDriver n)+s • diagonal (fun w : Fin (n+1) => F w.val)

/-- Physical coordinate flips are symmetric by involutivity. -/
theorem transverse_symm (n : ℕ) : (transverse n).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro z y
  simp only [transverse,Matrix.of_apply,star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : z = Annealing.flip i y ↔ y = Annealing.flip i z := by
    constructor <;> rintro rfl <;> rw [flip_twice]
  simp only [h]

/-- The full Hamiltonian is Hermitian for all real coefficients. -/
theorem hermitian (n : ℕ) (F : ℕ → ℝ) (d s : ℝ) :
    (full n F d s).IsHermitian := by
  have ht : (driver n).IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      ((transverse_symm n).smul (by simp [IsSelfAdjoint]))
  have hf : (diagonalCost n F).IsHermitian := Matrix.isHermitian_diagonal _
  exact ((ht.smul (k := d) (by simp [IsSelfAdjoint])).smul
    (k := 1-s) (by simp [IsSelfAdjoint])).add (hf.smul (by simp [IsSelfAdjoint]))

private theorem cost_action (F : ℕ → ℝ) (v : Fin (n+1) → ℝ) :
    diagonalCost n F *ᵥ (basis n *ᵥ v) =
      basis n *ᵥ (diagonal (fun w => F w.val) *ᵥ v) := by
  funext z
  rw [diagonalCost,mulVec_diagonal,expand,expand,mulVec_diagonal]
  simp only [index]
  ring

/-- Exact intertwinement of the two real matrices. It applies to
any cost depending only on the Hamming weight. -/
theorem intertwines (n : ℕ) (F : ℕ → ℝ) (d s : ℝ) :
    full n F d s * basis n = basis n * reduced n F d s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec,full,reduced,add_mulVec,smul_mulVec,smul_mulVec,
    smul_mulVec,driver_action,cost_action,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul]

/-- The reduced operator for the cost of Eq. (32) is the exact
one studied in the spike estimates. -/
theorem spike (n : ℕ) (d s : ℝ) :
    full n (spikeCost n) d s * basis n = basis n * spikeField n d s :=
  intertwines _ _ _ _

/-- The field of Eq. (18) gives the corrected cubic interpolation
on the invariant subspace, with no change of time parameter. -/
theorem cubic (n q : ℕ) (s : ℝ) :
    full n (cost13 q n) (Nat.choose (n-1) 2) s * basis n = basis n * symH q n s :=
  intertwines _ _ _ _

end Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector
