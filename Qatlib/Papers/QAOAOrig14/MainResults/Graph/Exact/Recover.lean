/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Coordinates
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact recovery of the original two angular periods
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization Real Set
variable {p : ℕ} {x : Coord p → ℝ}

/-- A phase in the original full period, with a deterministic
choice of zero on the seam. -/
def phase (c s : ℝ) : ℝ := if s < 0 then 2*π-arccos c else arccos c

/-- The phase always lies in the allowed full period. -/
theorem phase_mem (c s : ℝ) : phase c s ∈ Icc 0 (2*π) := by
  unfold phase
  split <;> constructor <;> linarith [arccos_nonneg c,arccos_le_pi c,pi_pos]

/-- A circle point determines a phase with exactly these two
trigonometric values, including both horizontal endpoints. -/
theorem phase_correct {c s : ℝ} (h : c^2+s^2 = 1) :
    cos (phase c s) = c ∧ sin (phase c s) = s := by
  have hc : cos (arccos c) = c :=
    cos_arccos (by nlinarith [sq_nonneg (c+1),sq_nonneg s])
      (by nlinarith [sq_nonneg (c-1),sq_nonneg s])
  have hs : sin (arccos c) = |s| := by
    rw [sin_arccos,show 1-c^2 = s^2 by linarith,sqrt_sq_eq_abs]
  unfold phase
  split
  · next ht =>
      rw [cos_two_pi_sub,sin_two_pi_sub,hc,hs,abs_of_neg ht,neg_neg]
      exact ⟨rfl,rfl⟩
  next ht =>
    rw [hc,hs,abs_of_nonneg (le_of_not_gt ht)]
    exact ⟨rfl,rfl⟩

/-- Decode algebraic coordinates to angles without presupposing
that the angles themselves are algebraic real numbers. -/
def decode (x : Coord p → ℝ) : Angles p :=
  (fun i => phase (signed x (false,false,i)) (signed x (false,true,i)),
   fun i => phase (signed x (true,false,i)) (signed x (true,true,i)))

/-- No decoded mixer leaves the original half-period. -/
theorem decode_box (h : Admissible x) : decode x ∈ box p := by
  constructor
  · exact ⟨fun _ => (phase_mem _ _).1,fun _ => (phase_mem _ _).1⟩
  constructor
  · intro i
    simp only [decode,phase,ite_eq_right (not_lt.mpr (h.2 i))]
    exact arccos_le_pi _
  exact fun _ => (phase_mem _ _).2

/-- The constraints describe the exact image of the physical angles. -/
theorem encode_decode (h : Admissible x) : encode (decode x) = x := by
  have he (b : Bool) (i : Fin p) :
      turn (decode x) b i = phase (signed x (b,false,i)) (signed x (b,true,i)) := by
    cases b <;> rfl
  funext k
  obtain ⟨b,c,i⟩ := k
  obtain ⟨hc,hs⟩ := phase_correct (h.1 b i)
  cases c
  · have ht := encode_cos (decode x) b i
    rw [he,hc] at ht
    unfold signed at ht
    linarith
  have ht := encode_sin (decode x) b i
  rw [he,hs] at ht
  unfold signed at ht
  linarith

/-- In particular, no extra feasible point is introduced by
the shift to the closed unit cube. -/
theorem physical_iff : Admissible x ↔ ∃ a ∈ box p, encode a = x := by
  refine ⟨fun h => ⟨decode x,decode_box h,encode_decode h⟩,?_⟩
  rintro ⟨a,ha,rfl⟩
  exact encode_allowed ha

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
