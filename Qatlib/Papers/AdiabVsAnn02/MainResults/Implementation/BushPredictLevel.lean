/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAllowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided accuracy for the original physical eigenvalues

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

/-- Physical lower estimate after absorbing the perpendicular component
and the projection mass into separate mesh errors. -/
theorem Centered.lower_prediction (h : Centered S) (q : Bool) :
    Under (Correction.predicted S q) (levelAt q S) := by
  obtain ⟨G,hg,hm,ho,hp⟩ := lower_direction h q
  have ht := (h.predicted q).normalized hm
  refine (under_right ht).trans (Under.trans ?_ hp)
  refine ((power_rate 2).mul (h.allowance hg q)).under ?_
  filter_upwards [h.regular,ho] with n hn hh
  exact packet_lower hn hh

/-- Physical upper estimate on a trial direction whose full comparison
mass is exactly one. -/
theorem Centered.upper_prediction (h : Centered S) (q : Bool) :
    Under (levelAt q S) (Correction.predicted S q) := by
  obtain ⟨G,hg,ht,hp⟩ := upper_direction h q
  refine hp.trans (((power_rate 2).mul (h.allowance hg q)).under ?_)
  filter_upwards [h.regular,ht] with n hn hh
  have he := packet_upper hn hh
  rwa [hh.unit,mul_one] at he

/-- A finite-spin first correction approximates the full, two-component
physical level to second order in the scaled energy units. -/
theorem Centered.accuracy (h : Centered S) (q : Bool) :
    Rate 2 (fun n => levelAt q S n-Correction.predicted S q n) :=
  (h.upper_prediction q).pair (h.lower_prediction q)

/-- Thus the difference of the finite corrected energies has the required
precision even though the common reference is not itself small. -/
theorem Centered.finite_gap (h : Centered S) :
    Rate 2 (fun n => bushGapAt n (S n)/core n-
      delta (comparison S n)-core n*(responseAt S true n-responseAt S false n)) := by
  refine ((h.accuracy true).sub (h.accuracy false)).congr ?_
  filter_upwards with n
  rw [← difference n (S n) reserveAt,levelAt,levelAt,Correction.predicted,
    Correction.predicted,delta]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
