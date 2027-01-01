/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locality in occupation number and cutoff-independent bounds on powers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- Acting on the first m levels only needs m+b levels, and every
larger cutoff yields exactly the same sequence of amplitudes. -/
def Local (b : ℕ) (X : Family) : Prop :=
  ∀ {m : ℕ} {v : State}, Low m v →
    ∃ w : State, Low (m+b) w ∧ ∀ D, m+b ≤ D → lift (X D) v = w

variable {b c m D E : ℕ} {X Y : Family} {v : State}

/-- The result of a local operator is independent of the cutoff once
it is large enough to contain its output. -/
theorem Local.eq (h : Local b X) (hv : Low m v) (hd : m+b ≤ D) (he : m+b ≤ E) :
    lift (X D) v = lift (X E) v := by
  obtain ⟨w,_,hw⟩ := h hv
  exact (hw D hd).trans (hw E he).symm

/-- The image of a low vector stays below the stated support bound. -/
theorem Local.low (h : Local b X) (hv : Low m v) (hd : m+b ≤ D) :
    Low (m+b) (lift (X D) v) := by
  obtain ⟨w,hw,he⟩ := h hv
  rw [he D hd]
  exact hw

/-- Locality is closed under sums of operators with the same width. -/
theorem Local.add (h : Local b X) (g : Local b Y) :
    Local b fun D => X D + Y D := by
  intro n z hz
  obtain ⟨v,hv,he⟩ := h hz
  obtain ⟨w,hw,hf⟩ := g hz
  refine ⟨v+w,fun i hi => ?_,fun D hd => ?_⟩
  · change v i + w i = 0
    rw [hv i hi,hw i hi,add_zero]
  rw [lift_add,he D hd,hf D hd]

/-- Taking a difference leaves the common width unchanged. -/
theorem Local.sub (h : Local b X) (g : Local b Y) :
    Local b fun D => X D - Y D := by
  intro n z hz
  obtain ⟨v,hv,he⟩ := h hz
  obtain ⟨w,hw,hf⟩ := g hz
  refine ⟨v-w,fun i hi => ?_,fun D hd => ?_⟩
  · change v i - w i = 0
    rw [hv i hi,hw i hi,sub_zero]
  rw [lift_sub,he D hd,hf D hd]

/-- A complex scalar does not increase the support width. -/
theorem Local.smul (h : Local b X) (a : ℂ) : Local b fun D => a • X D := by
  intro n z hz
  obtain ⟨v,hv,he⟩ := h hz
  refine ⟨a • v,fun i hi => ?_,fun D hd => ?_⟩
  · change a • v i = 0
    rw [hv i hi,smul_zero]
  rw [lift_smul,he D hd]

/-- Products add the widths in application order. -/
theorem Local.mul (h : Local b X) (g : Local c Y) :
    Local (c+b) fun D => X D * Y D := by
  intro n z hz
  obtain ⟨v,hv,he⟩ := g hz
  obtain ⟨w,hw,hf⟩ := h hv
  refine ⟨w,by rw [← Nat.add_assoc]; exact hw,fun D hd => ?_⟩
  rw [lift_mul,he D (by omega),hf D (by omega)]

/-- Powers of degree n can reach at most bn levels higher. -/
theorem Local.pow (h : Local b X) (n : ℕ) : Local (b*n) fun D => X D ^ n := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,pow_zero]
    exact fun {m v} hv => ⟨v,hv,fun D hd => (lift_one v).trans (hv.pad_cut hd)⟩
  | succ n ih =>
    simp only [Nat.mul_succ,pow_succ']
    exact h.mul ih

/-- The kth power measured on low states is controlled by the
operator norm at the smallest sufficient cutoff, uniformly in D. -/
theorem Local.power_bound (h : Local b X) (hn : ∀ d, ‖X d‖ ≤ d)
    (hv : Low m v) (k : ℕ) (hd : m+b*k ≤ D) :
    ‖onState (cut D v) (X D ^ k)‖ ≤ ((m+b*k:ℕ):ℝ)^k * ‖v‖ := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simpa only [pow_zero,onState_one,one_mul] using norm_cut D v
  rw [← norm_lift,Local.eq (h.pow k) hv hd le_rfl,norm_lift]
  refine (norm_state _ _).trans ?_
  exact mul_le_mul ((norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) (hn _) _))
    (norm_cut _ _) (norm_nonneg _) (by positivity)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
