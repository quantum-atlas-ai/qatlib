/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakPartition
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The peaks of the ground state comprise two disconnected adjacent pairs

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- The center has smaller amplitude than either of its two spine neighbors. -/
theorem no_middle (k : ℕ) : ¬IsLocalMax (graph k) wave apex := by
  intro h
  have ht := h (beam false (Fin.last k)) (by
    change _ ∈ neighbors apex
    simp [neighbors])
  have h' := inward_wave false (Fin.last k)
  rw [inward_last] at h'
  linarith [wave_pos (beam false (Fin.last k))]

/-- The first site and the tip on each side are the only weak maxima. -/
theorem peak_sites (x : Tree k) : IsLocalMax (graph k) wave x ↔
    ∃ s : Bool, x = tip s ∨ x = beam s 0 := by
  constructor
  · intro h
    induction x using sites with
    | center => exact (no_middle k h).elim
    | inner b =>
      have hi := h apex (by change _ ∈ neighbors _; simp [neighbors])
      rw [wave,wave] at hi
      exfalso
      linarith [show 0 < (2/3:ℝ)^(k+2) by positivity]
    | ends s => exact ⟨s,.inl rfl⟩
    | spine s i =>
      refine ⟨s,.inr (congrArg (beam s) (Fin.ext ?_))⟩
      by_contra hn
      change i.val ≠ 0 at hn
      have hi := h (prev s i) (by change _ ∈ neighbors _; simp [neighbors])
      rw [prev_wave,ite_eq_right hn] at hi
      linarith [wave_pos (beam s i)]
    | leaves s i b =>
      have hi := h (beam s i) (by change _ ∈ neighbors _; simp [neighbors])
      rw [wave,wave] at hi
      have hlt := mul_lt_of_lt_one_left (by positivity : 0 < (2/3:ℝ)^(i.val+1))
        (ratio_range i).2
      exact (hlt.not_ge hi).elim
  · rintro ⟨s,rfl|rfl⟩ y hy
    · change y ∈ neighbors (tip s) at hy
      rw [neighbors,Finset.mem_singleton] at hy
      rw [hy,wave,wave]
      norm_num
    · let i : Fin (k+1) := 0
      change y ∈ neighbors (beam s i) at hy
      simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at hy
      have hl (b) : wave (leaf s i b) ≤ wave (beam s i) := by
        rw [wave,wave]
        exact (mul_lt_of_lt_one_left (by positivity) (ratio_range i).2).le
      rcases hy with rfl|rfl|rfl|rfl
      · rw [prev_wave,ite_eq_left (show i.val = 0 from rfl),one_mul]
      · rw [inward_wave]
        exact (mul_lt_of_lt_one_left (wave_pos _) (by norm_num)).le
      · exact hl _
      · exact hl _

/-- Equal labels along peak edges cannot join the two tips. -/
theorem disconnected (k : ℕ) : ¬IsSinglePeaked (graph k) wave := by
  intro h
  have htip (s) : IsLocalMax (graph k) wave (tip s) :=
    (peak_sites _).mpr ⟨s,.inl rfl⟩
  have he : ∀ x y, IsLocalMax (graph k) wave x → IsLocalMax (graph k) wave y →
      (graph k).Adj x y → sign x = sign y := by
    intro x y hx hy ha
    change y ∈ neighbors x at ha
    obtain ⟨s,rfl|rfl⟩ := (peak_sites _).mp hx
    · rw [neighbors,Finset.mem_singleton] at ha
      subst y
      rfl
    · simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · rw [prev_sign]
        rfl
      · rw [inward] at hy ⊢
        split at hy
        · rename_i h0
          rw [dite_eq_left h0]
          rfl
        · exact (no_middle k hy).elim
      · rfl
      · rfl
  have ht := peak_partition sign he h (htip false) (htip true)
  norm_num [sign,phase] at ht

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
