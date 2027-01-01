/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reading out the unique optimal bit string

Only the weight-zero layer has zero terminal energy. Its
multiplicity is one. Projection leakage therefore controls
the actual probability of failure of a terminal measurement.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open LinearEvolution Matrix Real Set
open scoped Matrix.Norms.L2Operator
variable {n m : ℕ} {d : ℝ}
open Finset

/-- On a nontrivial physical instance the spike problem has zero
energy exactly at the all-zero weight. -/
theorem zero_iff (hn : 4 ≤ n) (i : Fin (n+1)) :
    spikeCost n i.val = 0 ↔ i=0 := by
  rw [spikeCost]
  by_cases h : i=0
  · subst i
    simp [show 0 ≠ n/4 by omega]
  · have hi : i.val ≠ 0 := fun e => h (Fin.ext e)
    split <;> simp [h,hi,show n ≠ 0 by omega]

/-- The spectral bottom at the problem endpoint is exactly zero. -/
theorem problem_zero (hn : 4 ≤ n) :
    groundEnergy (lift (spikeHP n)) = 0 := by
  let v : Fin (n+1) → ℝ := Pi.single 0 1
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp [v] at hh
  apply energy_zero (spikeHP_isHermitian _) problem_range hv
  funext i
  rw [spikeHP,mulVec_diagonal]
  by_cases h : i=0
  · rw [(zero_iff hn i).mpr h,zero_mul]; rfl
  · simp [v,h]

/-- Every state projected onto the final ground space has zero
amplitude in each nonoptimizing weight layer. -/
theorem endpoint_support (hm : 0 < m) (hd : 0 < d)
    (v : EuclideanSpace ℂ (Fin (4*m+1))) {i : Fin (4*m+1)} (hi : i ≠ 0) :
    (path hm hd).P 1 v i = 0 := by
  let D := path hm hd
  let z := D.P 1 v
  have hh : D.H 1 = lift (spikeHP (4*m)) := by
    unfold D
    rw [path_eq]
    simp [spikeField]
  have h : Isolated (D.H 1) (groundEnergy (D.H 1)) D.g :=
    D.isolated _ (right_mem_Icc.mpr zero_le_one)
  have ht : D.H 1*D.P 1 = groundEnergy (D.H 1) • D.P 1 := h.mul_proj
  rw [hh,problem_zero (by omega),zero_smul] at ht
  have he : lift (spikeHP (4*m)) z = 0 := DFunLike.congr_fun ht v
  have hu := congrArg (fun y : EuclideanSpace ℂ (Fin (4*m+1)) => y i) he
  change (Complex.ofRealHom.mapMatrix (spikeHP (4*m)) *ᵥ z.ofLp) i = 0 at hu
  have heq : Complex.ofRealHom.mapMatrix (spikeHP (4*m)) =
      diagonal (fun j : Fin (4*m+1) => (spikeCost (4*m) j.val:ℂ)) := by
    ext j k
    by_cases h : j=k <;> simp [spikeHP,h]
  rw [heq,mulVec_diagonal] at hu
  exact (mul_eq_zero.mp hu).resolve_left (Complex.ofReal_ne_zero.mpr
    (mt (zero_iff (by omega : 4 ≤ 4*m) i).mp hi))

/-- A bound on the final leakage amplitude gives a lower bound on
the probability of the unique optimum under a weight measurement. -/
theorem born_bound (hm : 0 < m) (hd : 0 < d)
    {v : EuclideanSpace ℂ (Fin (4*m+1))} (hv : ‖v‖ = 1)
    {ε : ℝ} (he : ‖(path hm hd).P 1 v-v‖ ≤ ε) : 1-ε^2 ≤ ‖v 0‖^2 := by
  let w := (path hm hd).P 1 v-v
  have hu : ∑ i, ‖v i‖^2 ≤ ‖v 0‖^2+∑ i, ‖w i‖^2 := by
    have h : ∑ i, ‖v i‖^2 ≤ ∑ i, ((if i=0 then ‖v 0‖^2 else 0)+‖w i‖^2) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i=0
      · subst i; simp
      · simp [w,hi,endpoint_support hm hd v hi]
    simpa [sum_add_distrib] using h
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  change ‖w‖^2 ≤ ε^2 at hs
  have ht := congrArg (fun x : ℝ => x^2) hv
  rw [EuclideanSpace.norm_sq_eq,one_pow] at ht
  rw [EuclideanSpace.norm_sq_eq] at hs
  linarith only [hs,ht,hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
