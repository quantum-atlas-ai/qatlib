/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform bounds on the weighted nodal and gradient moments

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

/-- Cap for the kth moment of the energy in the gradients themselves. -/
def gradientCap (K : ℝ) (k : ℕ) := (2*K+6*(3^k:ℝ)^2)*massCap K k

/-- The potential part controls the ordinary nodal moments. -/
theorem ChainState.nodal (h : ChainState n X T₁ u₁ d K) (hK : 0 < K) (k : ℕ) :
    (∑ i ∈ range (n+1), weightAt (X i)^k*mass₂ (u₁ i)) ≤ massCap K k := by
  refine le_trans (sum_le_sum fun i _ => ?_) (h.mass_bound hK k)
  rw [multiplier,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (weight_ge _) (by omega)) (mass₂_nonneg _)

/-- A single edge from the unweighted difference is controlled by the
weighted difference plus the mass at the far site. -/
theorem ChainState.edge_bound (h : ChainState n X T₁ u₁ d K) (hi : i < n) (k : ℕ) :
    weightAt (X i)^k*(T₁ i*mass₂ (u₁ (i+1)-u₁ i)) ≤
      2*(T₁ i*mass₂ (multiplier X k (i+1) • u₁ (i+1)-multiplier X k i • u₁ i)) +
        2*(3^k:ℝ)^2*(multiplier X k (i+1)^2*mass₂ (u₁ (i+1))) := by
  have ht := (h.links i hi).1
  have hu : weightAt (X i)^k ≤ multiplier X k i^2 := by
    rw [multiplier,← pow_mul]
    exact pow_le_pow_right₀ (weight_ge _) (by omega)
  refine (mul_le_mul_of_nonneg_right hu (mul_nonneg ht (mass₂_nonneg _))).trans ?_
  have hh := mul_le_mul_of_nonneg_left
    (gradient_bound (multiplier X k i) (multiplier X k (i+1)) (u₁ i) (u₁ (i+1))) ht
  linarith only [hh,mul_le_mul_of_nonneg_right (h.charges hi k).2 (mass₂_nonneg (u₁ (i+1)))]

/-- Every polynomially weighted kinetic energy is bounded independently
of the mesh even for an excited state. -/
theorem ChainState.gradients (h : ChainState n X T₁ u₁ d K) (hK : 0 < K) (k : ℕ) :
    (∑ i ∈ range n, weightAt (X i)^k*(T₁ i*mass₂ (u₁ (i+1)-u₁ i))) ≤ gradientCap K k := by
  refine (sum_le_sum (s := range n) fun _ hi => h.edge_bound (mem_range.mp hi) k).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hm := h.mass_bound hK k
  have hh := le_of_add_le_of_nonneg_right (h.combined k)
    (sum_nonneg fun i _ => mul_nonneg (weight_pos _).le
      (mul_nonneg (sq_nonneg _) (mass₂_nonneg _)))
  have ht : (∑ i ∈ range n, multiplier X k (i+1)^2*mass₂ (u₁ (i+1))) ≤ massCap K k := by
    rw [sum_range_succ'] at hm
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (mass₂_nonneg _))).trans hm
  unfold gradientCap
  linarith only [hh,mul_le_mul_of_nonneg_left ht (sq_nonneg ((3:ℝ)^k)),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K+2*(3^k:ℝ)^2)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
