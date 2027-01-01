/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPerturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Level predictions and the signed cost of leaving the chosen eigenline

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The comparison state at the desired index. -/
def selectedVec (S : ℕ → ℝ) (q : Bool) (n : ℕ) := (comparison S n).vec q

/-- The correction on this finite eigenstate, before the spin limit. -/
def responseAt (S : ℕ → ℝ) (q : Bool) (n : ℕ) :=
  Correction.correction (long n) (detune S n) (selectedVec S q n)

/-- Predicted physical level, with the common reference restored. -/
def predicted (S : ℕ → ℝ) (q : Bool) (n : ℕ) :=
  (comparison S n).val q+referenceLevel S reserveAt n+core n*responseAt S q n

/-- Mesh error coefficient from the two squared perturbation weights. -/
def allowance (S : ℕ → ℝ) (q : Bool) (n : ℕ) (g : ℕ → ℝ) :=
  let f := selectedVec S q n
  let Y := centeredField (long n) (detune S n) f
  6*(expense (long n) Y (kick (long n)) g+
    dot (long n) f g^2*expense (long n) Y (kick (long n)) f)

/-- Exact identity comparing the full corrected form with its value at the
reference eigenstate, before any sign choice. -/
theorem relative_eq (S : ℕ → ℝ) (q : Bool) (n : ℕ) (g : ℕ → ℝ) :
    packet S n g-predicted S q n*mass₁ (long n) g-surplus (comparison S n) q g =
    core n*effect (long n) (centeredField (long n) (detune S n) (selectedVec S q n))
      (kick (long n)) g := by
  rw [effect_eq,packet,predicted,responseAt,surplus]
  ring

/-- Absolute control of the signed variation by its perpendicular cost. -/
theorem relative_bound (S : ℕ → ℝ) (q : Bool) (n : ℕ) (g : ℕ → ℝ) :
    |packet S n g-predicted S q n*mass₁ (long n) g-surplus (comparison S n) q g| ≤
      graphSize (long n) (away (long n) (selectedVec S q n) g)/12+
      core n^2*allowance S q n g := by
  let f := selectedVec S q n
  have hu : mass₁ (long n) f = 1 := (comparison S n).unit q
  have hz : effect (long n) (centeredField (long n) (detune S n) f) (kick (long n)) f = 0 := by
    rw [effect_eq,hu,mul_one,sub_self]
  rw [relative_eq]
  refine (effect_bound _ _ _ g f (core n) hz).trans_eq ?_
  unfold allowance f
  ring

/-- Lower variational bound after eliminating every perpendicular contribution. -/
theorem packet_lower (h : Regular (comparison S n))
    (hf : q = true → dot (long n) (selectedVec S false n) g = 0) :
    predicted S q n*mass₁ (long n) g-packet S n g ≤ core n^2*allowance S q n g := by
  have ht := (abs_le.mp (relative_bound S q n g)).1
  have he := h.lower_control hf
  unfold selectedVec at ht
  linarith only [ht,he]

/-- Upper variational bound using the opposite sign on the low plane. -/
theorem packet_upper (h : Regular (comparison S n)) (hf : Trial (comparison S n) q g) :
    packet S n g-predicted S q n*mass₁ (long n) g ≤ core n^2*allowance S q n g := by
  have ht := (abs_le.mp (relative_bound S q n g)).2
  have he := h.upper_control hf
  unfold selectedVec at ht
  linarith only [ht,he]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
