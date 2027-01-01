/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Pinned
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Aligning either side of a grid with the bottom of a well

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- A quadratic comparison is sufficient up to the target energy.
One can discard all information above that energy. -/
def Truncated (a t H K : ℝ) : Prop :=
  ∀ x, min H (K*(x-t)^2) ≤ quartic a x-quartic a t

/-- A clamped mesh index and a common within-cell displacement. Outside
the mesh one only needs to control distances on the inward side. -/
theorem clamp (D : Grid) (t : ℝ) (m : ℕ) :
    ∃ k ≤ m, ∃ w ∈ Set.Icc (0:ℝ) D.step,
      (k = 0 ∨ D.atIndex k+w ≤ t) ∧ (k = m ∨ t ≤ D.atIndex k+w) := by
  have hh := D.positive
  induction m with
  | zero => exact ⟨0,le_rfl,0,⟨le_rfl,hh.le⟩,.inl rfl,.inl rfl⟩
  | succ m ih =>
    obtain ⟨k,hk,w,hw,hu,hv⟩ := ih
    by_cases h : t ≤ D.atIndex k+w
    · exact ⟨k,hk.trans (Nat.le_succ _),w,hw,hu,.inr h⟩
    have he := hv.resolve_right h
    subst k
    have hs : D.atIndex (m+1) = D.atIndex m+D.step := by
      simp only [Grid.atIndex,Nat.cast_add,Nat.cast_one]
      ring
    by_cases hl : D.atIndex (m+1) ≤ t
    · exact ⟨m+1,le_rfl,0,⟨le_rfl,hh.le⟩,.inr (by simpa using hl),.inl rfl⟩
    have h₁ := hw.1
    refine ⟨m,Nat.le_succ _,t-D.atIndex m,⟨?_,?_⟩,.inr ?_,.inr ?_⟩ <;> linarith

/-- Each covered cell pays at least the comparison potential at the
integer distance from the pin. The estimate remains true when clamped. -/
theorem Truncated.loss (ht : Truncated a t H K) (hK : 0 ≤ K)
    (hc : D.Covers (time a) (shiftBy (time a)) c) (hi : i ≤ D.last)
    (hr : |x-D.atIndex i| ≤ D.step) (hj : j*D.step ≤ |x-t|) :
    (quartic a t+origin a+H)-c i ≤ deficit H K D.step j := by
  have hv := (hc i hi).2 x hr
  rw [← shifted] at hv
  have hh : K*D.step^2*(j:ℝ)^2 ≤ K*(x-t)^2 := by
    rw [mul_assoc,mul_comm (D.step^2),← mul_pow,← sq_abs (x-t)]
    have he := D.positive
    gcongr
  have hl := (min_le_min_left H hh).trans (ht x)
  unfold deficit
  rcases le_total H (K*D.step^2*(j:ℝ)^2) with hm|hm
  · rw [min_eq_left hm] at hl
    exact le_max_of_le_left (by linarith)
  rw [min_eq_right hm] at hl
  exact le_max_of_le_right (by linarith)

/-- The same index suffices on the left and on the right. -/
theorem Truncated.sides (ht : Truncated a t H K) (hK : 0 ≤ K)
    (hc : D.Covers (time a) (shiftBy (time a)) c) :
    ∃ k ≤ D.last,
      (∀ j, j ≤ k → (quartic a t+origin a+H)-c (k-j) ≤ deficit H K D.step j) ∧
      (∀ j, j ≤ D.last-k → (quartic a t+origin a+H)-c (k+j) ≤ deficit H K D.step j) := by
  obtain ⟨k,hk,w,hw,hl,hr⟩ := clamp D t D.last
  have hd (i : ℕ) : |D.atIndex i+w-D.atIndex i| ≤ D.step := by
    rw [add_sub_cancel_left,abs_of_nonneg hw.1];exact hw.2
  refine ⟨k,hk,?_,?_⟩
  · intro j hj
    apply ht.loss hK hc ((Nat.sub_le _ _).trans hk) (hd _)
    rcases hl with hf|hf
    · rw [show j = 0 by omega,Nat.cast_zero,zero_mul]
      exact abs_nonneg _
    apply le_trans _ (neg_le_abs _)
    simp only [Grid.atIndex,Nat.cast_sub hj] at hf ⊢
    linarith
  intro j hj
  apply ht.loss hK hc (by omega) (hd _)
  rcases hr with hf|hf
  · rw [show j = 0 by omega,Nat.cast_zero,zero_mul]
    exact abs_nonneg _
  apply le_trans _ (le_abs_self _)
  simp only [Grid.atIndex,Nat.cast_add] at hf ⊢
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
