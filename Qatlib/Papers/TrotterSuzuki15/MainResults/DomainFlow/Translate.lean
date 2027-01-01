/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.PacketOps
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An isometric real translation and its pointwise Taylor estimate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- Shift a packet by a real time. -/
def shift (s : ℝ) (f : Packet) : Packet :=
  packet (fun x => f (x+s))
    (f.smooth.comp (contDiff_id.add contDiff_const)) (f.compact.comp_homeomorph (Homeomorph.addRight s))

/-- The shift action on representatives. -/
@[simp] theorem shift_eval (s : ℝ) (f : Packet) (x : ℝ) : shift s f x = f (x+s) := rfl

/-- Translation is an isometry for the concrete Hilbert norm. -/
theorem shift_norm (s : ℝ) (f : Packet) : ‖shift s f‖ = ‖f‖ := by
  have h : MeasurePreserving (fun x : ℝ => x+s) volume volume :=
    measurePreserving_add_right volume s
  have he : embed (shift s f) = Lp.compMeasurePreserving _ h (embed f) := by
    refine Lp.ext ?_
    have h₁ := Lp.coeFn_compMeasurePreserving (embed f) h
    have h₂ := h.quasiMeasurePreserving.ae_eq_comp (embed_ae f)
    exact (embed_ae _).trans (h₁.trans h₂).symm
  change ‖embed (shift s f)‖ = ‖embed f‖
  rw [he,Lp.norm_compMeasurePreserving]

/-- The actual translation gate is surjective, with the opposite
translation as its inverse. -/
def translation (s : ℝ) : Gate Packet where
  toFun := shift s
  invFun := shift (-s)
  left_inv := by intro f; ext x; simp
  right_inv := by intro f; ext x; simp
  map_add' := by intro f g; ext x; rfl
  map_smul' := by intro c f; ext x; rfl
  norm_map' := shift_norm s

/-- Exact pointwise form of a translation instruction. -/
@[simp] theorem translation_eval (s : ℝ) (f : Packet) (x : ℝ) :
    translation s f x = f (x+s) := rfl

/-- The derivative of a packet along a shifted spatial coordinate. -/
theorem shifted_derivative (f : Packet) (x s : ℝ) :
    HasDerivAt (fun t => f (x+t)) (diff f (x+s)) s := by
  simpa only [Function.comp_def,one_smul] using!
    (f.derivative (x+s)).scomp s ((hasDerivAt_id' s).const_add x)

/-- A uniform pointwise second-order bound, including negative
translation times. -/
theorem shift_remainder (f : Packet) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖diff (diff f) x‖ ≤ C) (x s : ℝ) :
    ‖f (x+s) - f x - (s:ℂ)*diff f x‖ ≤ C*s^2 := by
  let F := fun u : ℝ => f (x+u)
  have hF : ContDiff ℝ ∞ F := f.smooth.comp (contDiff_const.add contDiff_id)
  have h₁ : iteratedDeriv 1 F = fun u => diff f (x+u) := by
    rw [iteratedDeriv_one]
    exact funext fun u => (shifted_derivative f x u).deriv
  have h₂ : iteratedDeriv 2 F = fun u => diff (diff f) (x+u) := by
    rw [iteratedDeriv_succ,h₁]
    exact funext fun u => (shifted_derivative (diff f) x u).deriv
  have h := pf_taylor_before_norm_bound F hF 2 s C hc (by intro u _; rw [h₂]; exact hb _)
  rw [sub_sub]
  refine le_trans ?_ (show C*|s|^2/(Nat.factorial 2:ℝ) ≤ C*s^2 by
    rw [sq_abs]
    exact div_le_self (by positivity) (by norm_num [Nat.factorial]))
  simpa only [pfTaylorBefore,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h₁,
    iteratedDeriv_zero,F,add_zero,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,
    pow_zero,pow_one,div_one,Complex.real_smul,Complex.ofReal_one,one_mul] using h

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
