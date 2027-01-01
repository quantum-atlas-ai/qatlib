/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Rates
public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Ground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why the pulse-count overhead cannot hold uniformly down to zero time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
open Trajectory
variable {p : ℕ}

/-- Given two nonnegative factors, a sufficiently short positive
time makes both scaled real-valued charges strictly less than one. -/
theorem cheap {A B δ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hC : 0 < C) (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ δ ∧ C*(t*A) < 1 ∧ C*(t*B) < 1 := by
  let S := 1+C*(A+B)
  have hs : 0 < S := by unfold S; positivity
  let t := min (min 1 δ) (1/S)
  have ht : 0 < t := by unfold t; positivity
  have hu : t*S ≤ 1 := (le_div_iff₀ hs).mp (min_le_right _ _)
  have aux (x : ℝ) (h : C*x < S) : C*(t*x) < 1 := by
    rw [mul_left_comm]
    exact (mul_lt_mul_of_pos_left h ht).trans_le hu
  refine ⟨t,ht,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),aux A ?_,aux B ?_⟩
  · unfold S
    nlinarith
  unfold S
  nlinarith

/-- Even with ratio 8m tending to infinity, no absolute constant
for either printed real-valued scale suffices across all shrinking
times and precisions. This lower bound tests every possible word
on the vacuum alone and keeps the order and cutoff arbitrary. -/
theorem short_time (p m : ℕ) {δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ t ε : ℝ, 0 < t ∧ t ≤ δ ∧ 0 < ε ∧ ε ≤ t ∧ (m:ℝ)*t/ε = 8*m ∧
    ∀ w : List (Gate (Hilbert 1)),
      ‖evolution 1 t (inclusion 1 (mode 0)) - product w (inclusion 1 (mode 0))‖ ≤ ε →
      C * Fock.shape p m t ε < (w.length:ℝ) ∧ C * post m t ε < (w.length:ℝ) := by
  have ha : 0 ≤ orderFactor p (8*m) := by unfold orderFactor; positivity
  obtain ⟨t,ht,hb,hd',hx,hy⟩ := cheap ha (Real.exp_pos (Real.sqrt (Real.log (8*m)))).le hC hd
  have hr : (m:ℝ)*t/(t/8) = 8*m := by field_simp
  refine ⟨t,t/8,ht,hd',by positivity,by linarith,hr,fun w hw => ?_⟩
  have hl := needs_pulse ht hb w hw
  rw [shape_eq p (Nat.cast_nonneg _) ht (by positivity),post,hr]
  exact ⟨hx.trans_le hl,hy.trans_le hl⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
