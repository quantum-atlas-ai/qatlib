/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exterior contribution to every kinetic moment is uniformly bounded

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

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Moment control over just the interior bonds. -/
theorem interior_bound (hs : SmoothChain (restrictSpin V)) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      (∑ i ∈ range n, weightAt (coord n (anchor n+i))^k*
        (stiffness (long n) (anchor n+i)*(V n (anchor n+i+1)-V n (anchor n+i))^2)) ≤ C := by
  obtain ⟨C,_,hc⟩ := hs.edges.inner_sum (fun n => Nat.le_succ n) k
  refine ⟨2*C,?_⟩
  filter_upwards [aligned_bounds,hc] with n hn hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm zero_le_two)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← edge_match,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hn i (mem_range.mp hi).le).2 (sq_nonneg _))
    (pow_pos (weight_pos _) _).le

/-- A common bound on the edge sum outside the shorter interval, including
the crossing edges at both ends. -/
theorem outer_bound (h : Moments (fun n => long n+1) coord (fun n i => V n i^2)) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      (∑ i ∈ range (long n) \ window n n, weightAt (coord n i)^k*
        (stiffness (long n) i*(V n (i+1)-V n i)^2)) ≤ C := by
  obtain ⟨C,_,hh⟩ := h.bound (k+4)
  let A : ℝ := 4/margin^4*2^(k+4)
  have hp := margin_pos
  have ha : 0 < A := by unfold A;positivity
  refine ⟨A*(2*C),?_⟩
  filter_upwards [outer_stiffness,hh] with n hn hm
  let f := fun i => weightAt (coord n i)^(k+4)*V n i^2
  have hf (i : ℕ) : 0 ≤ f i := mul_nonneg (pow_pos (weight_pos _) _).le (sq_nonneg _)
  have ht := (charge_ends hf (long n)).trans (mul_le_mul_of_nonneg_left hm zero_le_two)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht ha.le)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show range (long n) \ window n n ⊆ range (long n) from sdiff_subset) fun i _ _ => mul_nonneg ha.le (add_nonneg (hf i) (hf (i+1))))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hr⟩ := mem_sdiff.mp hi
  exact exterior_charge k (V n) (hn i (mem_range.mp hl) hr)

/-- The interior estimates and outer mass control suffice for all moments
of the full auxiliary gradient, even in the presence of an abrupt cutoff. -/
theorem restore_spin (hm : Moments (fun n => long n+1) coord (fun n i => V n i^2))
    (hs : SmoothChain (restrictSpin V)) : SmoothSpin long V := by
  refine ⟨hm,moments_of (Eventually.of_forall fun n i hi =>
    mul_nonneg (stiffness_bounds hi).1 (sq_nonneg _)) ?_⟩
  intro k
  obtain ⟨C,hc⟩ := interior_bound hs k
  obtain ⟨D,hd⟩ := outer_bound hm k
  refine ⟨C+D,?_⟩
  filter_upwards [hc,hd,aligned_fits] with n hn hm ht
  rw [window_split ht.le]
  exact add_le_add hn hm

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
