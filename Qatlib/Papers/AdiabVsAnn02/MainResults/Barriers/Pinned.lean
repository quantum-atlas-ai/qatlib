/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Deficit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Kinetic control of the two independent sides of a constrained grid

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- Pinning the first node forces a linear pointwise bound on mass in
terms of the kinetic energy on this side only. -/
theorem pin_mass (hf : f 0 = 0) (hi : i ≤ m) : f i ^ 2 ≤ (i:ℝ)*jumps m f := by
  have h := sum_mul_sq_le_sq_mul_sq (range i) (fun _ => (1:ℝ))
    (fun j => f (j+1)-f j)
  simp only [one_mul,sum_range_sub,hf,sub_zero,one_pow,sum_const,card_range,nsmul_eq_mul,
    mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => sq_nonneg _)

/-- Bound the total missing potential by the kinetic term on one side.
The side is enumerated from the pinned node outward. -/
theorem pinned_side (hf : f 0 = 0) (hK : 0 < K) (hh : 0 < h)
    (hT : H^2 ≤ 4*K*kineticRate)
    (hc : ∀ i, i ≤ m → E-c i ≤ deficit H K h i) :
    ∑ i ∈ range (m+1), (E-c i)*f i^2 ≤ kineticRate/h^2*jumps m f := by
  calc
    _ ≤ ∑ i ∈ range (m+1), ((i:ℝ)*deficit H K h i)*jumps m f := by
      refine sum_le_sum fun i hi => ?_
      have hu := Nat.le_of_lt_succ (mem_range.mp hi)
      have hp : 0 ≤ deficit H K h i := le_max_left _ _
      rw [mul_comm (i:ℝ),mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hc i hu) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pin_mass hf hu) hp)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (jumps_nonneg _ _)
      rw [le_div_iff₀ (sq_pos_of_pos hh),mul_comm]
      exact budget hK hT h m

/-- Sum the nodes on the two sides. A zero value at the pin makes its
duplication harmless. -/
theorem split_sum (hk : k ≤ m) (hg : g k = 0) :
    ∑ i ∈ range (m+1), g i =
      (∑ i ∈ range (k+1), g (k-i)) + ∑ i ∈ range (m-k+1), g (k+i) := by
  have hv : (∑ i ∈ range (k+1), g (k-i)) = ∑ i ∈ range k, g i := by
    have he := sum_range_reflect g (k+1)
    simpa [sum_range_succ,hg] using he
  rw [hv,show m+1 = k+(m-k+1) by omega,sum_range_add]

/-- The corresponding partition of the kinetic term counts each edge
exactly once, in either orientation. -/
theorem split_jumps (hk : k ≤ m) (f : ℕ → ℝ) :
    jumps m f = jumps k (fun j => f (k-j)) + jumps (m-k) (fun j => f (k+j)) := by
  let w (j : ℕ) := (f (j+1)-f j)^2
  have hl : jumps k (fun j => f (k-j)) = ∑ i ∈ range k, w i := by
    rw [jumps,← sum_range_reflect w k]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    dsimp only [w]
    rw [sub_sq_comm,show k-1-i+1 = k-i by omega,show k-1-i = k-(i+1) by omega]
  have hr : jumps (m-k) (fun j => f (k+j)) = ∑ i ∈ range (m-k), w (k+i) := by
    simp only [jumps,w,Nat.add_assoc]
  rw [hl,hr,← sum_range_add,Nat.add_sub_of_le hk]
  rfl

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
