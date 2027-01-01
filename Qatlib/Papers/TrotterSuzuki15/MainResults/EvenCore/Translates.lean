/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Annihilator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial closure of the translated compact packets
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- Position multiplication on the real-line packet domain. -/
def position : Operator Packet := times id contDiff_id

/-- Powers of position remain ordinary pointwise powers. -/
theorem position_power (n : ℕ) (v : Packet) (x : ℝ) :
    ((position^n) v) x = (x:ℂ)^n * v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,position,times_eval]
    change (x:ℂ)*((position^n) v x) = _
    rw [ih,pow_succ',mul_assoc]

/-- Position multiplication past a translate introduces
only a scalar linear in its displacement. -/
theorem position_translation (s : ℝ) (v : Packet) :
    position (translation (-s) v) =
      translation (-s) (position v) + (s:ℂ) • translation (-s) v := by
  ext t
  simp only [position,times_eval,translation_eval,add_eval,complex_eval,id_eq,
    Complex.ofReal_add,Complex.ofReal_neg]
  ring

/-- Differentiation commutes with every spatial translation. -/
theorem diff_translation (s : ℝ) (v : Packet) :
    diff (translation s v) = translation s (diff v) := by
  ext t
  have hh : HasDerivAt (fun x => v (x+s)) (diff v (t+s)) t := by
    simpa only [add_comm s] using shifted_derivative v s t
  exact hh.deriv

/-- Finite linear combinations of polynomial multiples of
translated packets. Each coefficient is a function of the
translation parameter and all base packets are fixed. -/
inductive Translates : (ℝ → Packet) → Prop
  /-- The translate of a fixed packet is included. -/
  | fixed (v : Packet) : Translates (fun s => translation (-s) v)
  /-- Pointwise sums are included. -/
  | add {F G : ℝ → Packet} : Translates F → Translates G → Translates (fun s => F s + G s)
  /-- Multiplication by a fixed complex scalar. -/
  | scale (c : ℂ) {F : ℝ → Packet} : Translates F → Translates (fun s => c • F s)
  /-- Multiplication by the real translation parameter. -/
  | linear {F : ℝ → Packet} : Translates F → Translates (fun s => (s:ℂ) • F s)

variable {F G : ℝ → Packet}

/-- Taking pointwise differences also preserves this class. -/
theorem Translates.sub (h : Translates F) (hg : Translates G) :
    Translates (fun s => F s - G s) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (hg.scale (-1))

/-- Polynomial translations are stable under spatial derivatives. -/
theorem Translates.differentiate (h : Translates F) : Translates (fun s => diff (F s)) := by
  induction h with
  | fixed v => simpa only [diff_translation] using Translates.fixed (diff v)
  | add _ _ ih jh => simpa only [map_add] using ih.add jh
  | scale c _ ih => simpa only [map_smul] using ih.scale c
  | linear _ ih => simpa only [map_smul] using ih.linear

/-- Multiplication by position preserves the same class. -/
theorem Translates.multiply (h : Translates F) : Translates (fun s => position (F s)) := by
  induction h with
  | fixed v =>
    simpa only [position_translation] using
      (Translates.fixed (position v)).add (Translates.fixed v).linear
  | add _ _ ih jh => simpa only [map_add] using ih.add jh
  | scale c _ ih => simpa only [map_smul] using ih.scale c
  | linear _ ih => simpa only [map_smul] using ih.linear

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
