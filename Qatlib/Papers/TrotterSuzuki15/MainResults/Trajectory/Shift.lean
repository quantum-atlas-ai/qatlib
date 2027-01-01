/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local-to-global error along the entire unsegmented orbit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- On segment i the input to the local estimate is the exact state
at time i d. A bound on the defect along the full trajectory therefore
controls each step without requiring equal local errors. -/
theorem shifted (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (v : Space I)
    (h : ∀ X ∈ xs, Xᴴ = -X) {d C t : ℝ} (hd : 0 ≤ d)
    (hb : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 d,
      ‖onState (orbit H v s) (pfLeftGenerator xs u - H)‖ ≤ C)
    (i : ℕ) (hi : (i:ℝ)*d + d ≤ t) :
    ‖onState (orbit H v (i*d)) (suzukiExponentialWord xs d) -
      orbit H v (i*d+d)‖ ≤ C*d := by
  rw [← orbit_add]
  refine variation xs H _ h hd fun u hu => ?_
  rw [orbit_add]
  have hu0 := hu.1
  exact hb _ ⟨by positivity, (add_le_add_right hu.2 _).trans hi⟩ u hu

/-- Iterating the identical exponential block accumulates only the
sum of the shifted state errors, because every block is unitary. -/
theorem telescope (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (v : Space I)
    (h : ∀ X ∈ xs, Xᴴ = -X) {d C t : ℝ} (hd : 0 ≤ d)
    (hb : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 d,
      ‖onState (orbit H v s) (pfLeftGenerator xs u - H)‖ ≤ C)
    (n : ℕ) (hn : (n:ℝ)*d ≤ t) :
    ‖onState v ((suzukiExponentialWord xs d)^n) - orbit H v (n*d)‖ ≤
      C*((n:ℝ)*d) := by
  induction n with
  | zero => simp [onState_one,orbit_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    let W := suzukiExponentialWord xs d
    let z := orbit H v (n*d)
    have h1 : ‖onState (onState v (W^n)) W - onState z W‖ ≤ C*(n*d) := by
      rw [← onState_sub]
      exact (contract _ (pf_word_unitary xs d h)).trans (ih (by linarith))
    have h2 := shifted xs H v h hd hb n hn
    rw [pow_succ',onState_mul,Nat.cast_succ,add_mul,one_mul,mul_add C,
      ← sub_add_sub_cancel _ (onState z W)]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- A uniform defect estimate puts the r-segment product of the
specified generators within C t of the exact evolved vector. -/
theorem segmented (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (v : Space I)
    (h : ∀ X ∈ xs, Xᴴ = -X) {r : ℕ} (hr : 0 < r) {C t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 (t/r),
      ‖onState (orbit H v s) (pfLeftGenerator xs u - H)‖ ≤ C) :
    ‖onState v ((suzukiExponentialWord xs (t/r))^r) - orbit H v t‖ ≤ C*t := by
  have he : (r:ℝ)*(t/r) = t := mul_div_cancel₀ _ (by positivity)
  simpa only [he] using telescope xs H v h (by positivity) hb r he.le

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
