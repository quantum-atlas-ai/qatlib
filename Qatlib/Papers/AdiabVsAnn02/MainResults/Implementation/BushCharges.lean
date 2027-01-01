/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushChainState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moment inequalities from the weighted chain equation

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

/-- A link variation can be charged to either adjacent vertex. -/
theorem ChainState.charges (h : ChainState n X T₁ u₁ d K) (hi : i < n) (k : ℕ) :
    T₁ i*(multiplier X k (i+1)-multiplier X k i)^2 ≤ (3^k:ℝ)^2*multiplier X k i^2 ∧
    T₁ i*(multiplier X k (i+1)-multiplier X k i)^2 ≤ (3^k:ℝ)^2*multiplier X k (i+1)^2 := by
  obtain ⟨ht,hc⟩ := h.links _ hi
  exact ⟨step_cost ht hc h.step (h.grid _ hi) k,by
    rw [sub_sq_comm]
    exact step_cost ht hc h.step (by rw [abs_sub_comm];exact h.grid _ hi) k⟩

/-- Cross terms of the weighted equation, estimated on the actual finite chain. -/
theorem ChainState.cross (h : ChainState n X T₁ u₁ d K) (k : ℕ) :
    (∑ i ∈ range n, T₁ i*(multiplier X k (i+1)-multiplier X k i)^2*pair₂ (u₁ i) (u₁ (i+1))) ≤
      (3^k:ℝ)^2*(2*∑ i ∈ range (n+1), multiplier X k i^2*mass₂ (u₁ i)) := by
  let F := fun i => multiplier X k i^2*mass₂ (u₁ i)
  have hf (i : ℕ) : 0 ≤ F i := mul_nonneg (sq_nonneg _) (mass₂_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_ends hf n) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hr⟩ := h.charges (mem_range.mp hi) k
  have ht := (h.links _ (mem_range.mp hi)).1
  refine (mul_le_mul_of_nonneg_left (pair_upper _ _) (mul_nonneg ht (sq_nonneg _))).trans ?_
  rw [mul_add,mul_add]
  unfold F
  rw [← mul_assoc (((3:ℝ)^k)^2),← mul_assoc (((3:ℝ)^k)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right hl (mass₂_nonneg _))
    (mul_le_mul_of_nonneg_right hr (mass₂_nonneg _))

/-- Uniform control of the weighted gradient and of one further moment. -/
theorem ChainState.combined (h : ChainState n X T₁ u₁ d K) (k : ℕ) :
    (∑ i ∈ range (n+1), weightAt (X i)*(multiplier X k i^2*mass₂ (u₁ i))) +
      (∑ i ∈ range n, T₁ i*
        mass₂ (multiplier X k (i+1) • u₁ (i+1)-multiplier X k i • u₁ i)) ≤
    (K+2*(3^k:ℝ)^2)*(∑ i ∈ range (n+1), multiplier X k i^2*mass₂ (u₁ i)) := by
  exact (h.energy (multiplier X k)).trans ((add_le_add le_rfl (h.cross k)).trans_eq (by ring))

/-- Moment constant for a given spectral cap and polynomial degree. -/
def massCap (K : ℝ) (k : ℕ) := 2*(2*(K+2*(3^k:ℝ)^2))^(k*2)

/-- A bound independent of the number of sites and of the mesh. -/
theorem ChainState.mass_bound (h : ChainState n X T₁ u₁ d K) (hK : 0 < K) (k : ℕ) :
    (∑ i ∈ range (n+1), multiplier X k i^2*mass₂ (u₁ i)) ≤ massCap K k := by
  have hh := le_of_add_le_of_nonneg_left (h.combined k)
    (sum_nonneg fun i hi => mul_nonneg (h.links i (mem_range.mp hi)).1 (mass₂_nonneg _))
  have he (i : ℕ) : multiplier X k i^2 = weightAt (X i)^(k*2) := by rw [multiplier,pow_mul]
  simp only [he] at hh ⊢
  exact absorb (fun i => weightAt (X i)) (fun i => mass₂ (u₁ i)) (by positivity)
    (fun _ _ => (weight_pos _).le) (fun _ _ => mass₂_nonneg _) h.unit.le hh

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
