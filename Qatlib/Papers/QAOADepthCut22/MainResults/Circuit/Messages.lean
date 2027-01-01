/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Interaction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite message iteration in exponential form

Pair a path with its global sign reversal. A child contributes
the cosine average of Eq. (4.15), while the readout at the two
roots retains the sine term of Eq. (4.16).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

variable {p : ℕ} (β γ : Fin p → ℝ) (D : ℕ)

/-- Incoming message from a child with `k` remaining generations. -/
def incoming (k : ℕ) (a : Bits p) : ℂ :=
  ∑ b, f β b * HD β γ D k b * link γ D a b

private theorem average (F H : Bits p → ℂ)
    (h : ∀ b, F b + F (fun i => !(b i)) = H b + H b) : ∑ b, F b = ∑ b, H b := by
  let neg : Equiv.Perm (Bits p) := ⟨fun a i => !(a i),fun a i => !(a i),
    fun _ => by funext; simp,fun _ => by funext; simp⟩
  have he : (∑ b, F b) + ∑ b, F b = (∑ b, H b) + ∑ b, H b := by
    have hr : (∑ b, F b) + ∑ b, F (neg b) = (∑ b, H b) + ∑ b, H b := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => h b
    rw [Equiv.sum_comp neg F] at hr
    exact hr
  linear_combination he / 2

/-- One branch averaged over sign reversal. -/
theorem incoming_cos (k : ℕ) (a : Bits p) :
    incoming β γ D k a = ∑ b, f β b * HD β γ D k b * kernel γ D a b := by
  apply average
  intro b
  rw [neg_weight,hd_neg,link_flip,link_expand]
  ring

/-- Eq. (4.11) for the original finite messages of Eq. (3.7). -/
theorem hd_exponential (k : ℕ) (a : Bits p) :
    HD β γ D (k+1) a = (incoming β γ D k a)^D := by rw [incoming_cos,hd_step]

/-- The two remaining root sums in Eq. (4.12). -/
def rootSum (k : ℕ) : ℂ :=
  ∑ a, ∑ b, (sgn (a (middle p)) (b (middle p)) : ℂ) * f β a * f β b *
    HD β γ D k a * HD β γ D k b * link γ D a b

/-- Eq. (4.16) at any number of contractions. -/
theorem root_sine (k : ℕ) :
    rootSum β γ D k =
      -Complex.I * ∑ a, ∑ b, (sgn (a (middle p)) (b (middle p)) : ℂ) * f β a * f β b *
        HD β γ D k a * HD β γ D k b * (Real.sin (dot (Gamma γ) a b / Real.sqrt D) : ℂ) := by
  rw [rootSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  apply average
  intro b
  have he : sgn (a (middle p)) (!(b (middle p))) = -sgn (a (middle p)) (b (middle p)) := by
    rw [sgn_symm,sgn_flip,sgn_symm]
  rw [he,Complex.ofReal_neg,neg_weight,hd_neg,link_flip,link_expand]
  ring

/-- The exact prefactor in the fixed PDF, Eqs. (3.8) and (4.17). -/
theorem nuPF_root :
    nuPF β γ D = -(Real.sqrt D : ℂ)/2 * rootSum β γ D p := by
  rw [root_sine]
  unfold nuPF middle
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
