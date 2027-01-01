/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushProjectStep
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushProjectNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy of the projected finite vector with the exact mesh error

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- A pointwise comparison of the scaled link, preserving its leading
coefficient, with an extra term paid from the discarded amplitude. -/
theorem projection_edge (hs : Safe n s β) (hc : 0 ≤ C)
    (ht : turn n s ≤ C*Oscillator.mesh n) (hi : i < n) (u : ℕ → ℝ × ℝ) :
    conduct n s i*(lower n s u (i+1)-lower n s u i)^2 ≤
      (1+Oscillator.mesh n)*link n s i (u i) (u (i+1))+
        4*C*missing n s u i+C^2*Oscillator.mesh n*mass₂ (u i) := by
  obtain ⟨hl,hr⟩ := conduct_bounds hs.inside hi
  have he := (ray_step hs.inside n i).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  exact projection_step (direction_unit _) (direction_unit _) (mesh_pos n)
    (pow_le_one₀ (core_pos _).le (core_le_one _)) hl hr hc he

/-- Control the full scalar energy at the reference shift. No coarse
cutoff or fixed limiting eigenfunction is involved. -/
theorem projection_cost (hs : Safe n s reserveAt) (hc : 0 ≤ C)
    (ht : turn n s ≤ C*Oscillator.mesh n) (u : ℕ → ℝ × ℝ) :
    scalarCost n s (lower n s u) ≤ (1+Oscillator.mesh n)*form n s reserveAt u+
      4*C*(total n u-mass₁ n (lower n s u))+C^2*Oscillator.mesh n*total n u := by
  have hp := mesh_pos n
  have hv : weighted n (Oscillator.weight n s reserveAt) (lower n s u) ≤
      (1+Oscillator.mesh n)*(∑ i ∈ range (n+1), layer n s reserveAt i (u i)) := by
    rw [weighted,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have ht := Nat.le_of_lt_succ (mem_range.mp hi)
    have hw := projection_layer hs ht u
    have hz := mul_nonneg (zero_le_one.trans (hs.one ht)) (sq_nonneg (lower n s u i))
    exact hw.trans (le_mul_of_one_le_left (hz.trans hw) (le_add_of_nonneg_right hp.le))
  have hk := sum_le_sum (s := range n) fun i hi => projection_edge hs hc ht (mem_range.mp hi) u
  simp only [sum_add_distrib,← mul_sum] at hk
  have hm : (∑ i ∈ range n, missing n s u i) ≤ total n u-mass₁ n (lower n s u) := by
    rw [← missing_eq,sum_range_succ]
    exact le_add_of_nonneg_right (missing_nonneg _ _ _ _)
  have hx : (∑ i ∈ range n, mass₂ (u i)) ≤ total n u := by
    rw [total,sum_range_succ]
    exact le_add_of_nonneg_right (mass₂_nonneg _)
  rw [scalarCost,form,motion]
  unfold conduct at hk
  linarith only [hv,hk,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*C),
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C^2*Oscillator.mesh n)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
