/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Signs
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the signs in the two hyperedge sums

A parent has D distinct branches, each with k = q−1 child sites.
Both the signs of the branches and the sign of the central edge
may vary. The central readout includes the coupling from Eq. (8.1),
so its sign disappears with the one in the exponential.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable (k : ℕ) {p : ℕ} (β γ : Fin p → ℝ) (D : ℕ)

/-- The signed observable on the central hyperedge after contracting
all its attached branches. -/
def central (s : Bool) :=
  ∑ b : Paths p (k+1), (spin s : ℂ) * (product b (middle p) : ℂ) *
    weight β (message k β γ D p) b * signedKernel s (phase γ b / Real.sqrt D)

/-- The central cosine terms cancel, leaving exactly the sine of
Eq. (8.16) with the sign of the observable included. -/
theorem central_sine (s : Bool) :
    central k β γ D s = Complex.I *
      ∑ b : Paths p (k+1), (Real.sin (phase γ b / Real.sqrt D) : ℂ) *
        ((product b (middle p) : ℂ) * weight β (message k β γ D p) b) := by
  rw [central,Finset.mul_sum]
  refine average_sum (invert 0) _ _ fun b => ?_
  rw [product_invert,weight_invert,phase_invert,neg_div,Complex.ofReal_neg]
  have h := kernel_difference s (phase γ b / Real.sqrt D)
  calc
    _ = (product b (middle p) : ℂ) * weight β (message k β γ D p) b *
        ((spin s : ℂ) * (signedKernel s (phase γ b / Real.sqrt D) -
          signedKernel s (-(phase γ b / Real.sqrt D)))) := by ring
    _ = _ := by rw [h];ring

/-- The coefficient in Eq. (8.8) does not depend on the central sign. -/
theorem central_value (s : Bool) :
    (Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) : ℂ) * central k β γ D s =
    finiteValue k β γ D := by
  rw [central_sine,finiteValue]
  ring

variable [NeZero k]

/-- The sine terms in a single branch cancel by inverting one
complete child path. -/
theorem branch_cosine (s : Bool) (a : Bits p) (m : ℕ) :
    ∑ b : Paths p k, weight β (message k β γ D m) b *
        signedKernel s (attached γ a b / Real.sqrt D) =
    ∑ b : Paths p k, weight β (message k β γ D m) b *
        (Real.cos (attached γ a b / Real.sqrt D) : ℂ) := by
  refine average_sum (invert 0) _ _ fun b => ?_
  rw [weight_invert,attached_invert,neg_div,← mul_add,kernel_sum,mul_left_comm]

/-- Joint sum over all D signed branches at a single parent, with no
requirement that the signs of any two branches agree. -/
theorem branch_product (sign : Fin D → Bool) (a : Bits p) (m : ℕ) :
    ∑ b : Fin D → Paths p k, (∏ i, weight β (message k β γ D m) (b i) *
      signedKernel (sign i) (attached γ a (b i) / Real.sqrt D)) =
    message k β γ D (m+1) a := by
  rw [← Fintype.prod_sum (fun i : Fin D => fun b : Paths p k =>
    weight β (message k β γ D m) b * signedKernel (sign i) (attached γ a b / Real.sqrt D))]
  simp only [branch_cosine,Finset.prod_const,Finset.card_univ,Fintype.card_fin,message]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
