/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Readout from the true terminal eigenspace on the bit basis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- At the final time the physical ground energy is zero. -/
theorem terminal_zero (hq : 3 ≤ q) (hn : 4 ≤ n) :
    groundEnergy (Hamiltonian q n 1) = 0 := by
  have hh := ground_isLeast (lift_self (symmetric q n 1))
  have hp := (spectrum_box hq hn (Set.right_mem_Icc.mpr zero_le_one) hh.1).1
  apply le_antisymm _ hp
  let v : Fin (n+1) → ℝ := Pi.single 0 1
  have hv : ∑ i, v i^2 = 1 := by simp [v,Pi.single_apply]
  refine Triple.ground_le_sector hv ?_
  simp only [symH,sub_self,zero_smul,one_smul,zero_add,symHP]
  funext i
  rw [mulVec_diagonal]
  by_cases hi : i = 0
  · simp [hi,cost13_zero]
  simp [v,hi]

/-- Any ground-space vector at the terminal time has a single possible
nonzero computational coordinate. -/
theorem terminal_support (hq : 3 ≤ q) (hn : 4 ≤ n)
    {v : Whole n} (hv : InGround q n 1 v) {z : Bits n} (hz : z ≠ (fun _ => false)) :
    v z = 0 := by
  rw [InGround,terminal_zero hq hn,Complex.ofReal_zero,zero_smul] at hv
  have hu := congrArg (fun y : Whole n => y z) hv
  change (Complex.ofRealHom.mapMatrix (matrix q n 1) *ᵥ v.ofLp) z = 0 at hu
  have he : Complex.ofRealHom.mapMatrix (matrix q n 1) =
      Matrix.diagonal (fun x : Bits n => (cost13 q n (hammingWeight x):ℂ)) := by
    simp only [matrix,full,sub_self,zero_smul,one_smul,zero_add,diagonalCost]
    ext x y
    by_cases h : x = y <;> simp [h]
  rw [he,mulVec_diagonal] at hu
  exact (mul_eq_zero.mp hu).resolve_left (Complex.ofReal_ne_zero.mpr
    (mt (price_zero hq hn z).mp hz))

/-- The probability of reading the unique optimum is at least one
minus the squared error to any terminal ground vector. -/
theorem readout (hq : 3 ≤ q) (hn : 4 ≤ n) {v w : Whole n} (hv : ‖v‖ = 1)
    (hw : InGround q n 1 w) (he : ‖v-w‖ ≤ ε) :
    ‖v (fun _ => false)‖^2 ∈ Set.Icc (1-ε^2) 1 := by
  let z : Bits n := fun _ => false
  have hh : ∑ i, ‖v i‖^2 = 1 := by rw [← EuclideanSpace.norm_sq_eq,hv,one_pow]
  have hs : ∑ i, ‖(v-w) i‖^2 ≤ ε^2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  have hu : ∑ i, ‖v i‖^2 ≤ ‖v z‖^2+∑ i, ‖(v-w) i‖^2 := by
    have hk : ∑ i, ‖v i‖^2 ≤ ∑ i, ((if i=z then ‖v z‖^2 else 0)+‖(v-w) i‖^2) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i = z
      · simp [hi]
      simp [hi,terminal_support hq hn hw hi]
    simpa [sum_add_distrib] using hk
  change ‖v z‖^2 ∈ _
  exact ⟨by linarith only [hh,hs,hu],
    (single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (mem_univ z)).trans_eq hh⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
