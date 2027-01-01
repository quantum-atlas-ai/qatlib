/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Rational
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Grid
public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Readout
import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.State
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bound the loss on a rational mesh over the printed angle interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open GridBound (width)
open Expansion

variable {N k : ℕ}

open Qatlib.Papers.QAOAOrig14.MainResults.Optimization (point point_mem point_close)
open Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity (mean_error)
open Physical

/-- Relative positions of N+1 equally spaced trial points. -/
def relative (i : Fin (N+1)) : ℚ := 2 * i.val / N - 1

/-- Angle considered by the rational comparison. -/
def sample (D : ℕ) (i : Fin (N+1)) := width D * (relative i : ℝ)

/-- Translation of the ordinary positive mesh by the half-width. -/
theorem translated (D : ℕ) (i : Fin (N+1)) :
    sample D i = point (2 * width D) i - width D := by
  unfold sample relative point
  push_cast
  ring

/-- Trials stay in range, endpoints included. -/
theorem sample_le (D : ℕ) (hN : 0 < N) (i : Fin (N+1)) : |sample D i| ≤ width D := by
  have hw : 0 ≤ width D := by unfold width; positivity
  have he := point_mem hN (show 0 ≤ 2 * width D by positivity) i
  rw [translated,abs_le]
  constructor <;> linarith only [he.1,he.2]

/-- One-phase sensitivity obtained from the full circuit bound. -/
theorem lip (A : E3Instance n) (γ ξ : ℝ) :
    |value A γ - value A ξ| ≤ 2 * (A.numEquations:ℝ)^2 * |γ - ξ| := by
  have h := mean_error (clauses A) (p := 1) (fun _ => Real.pi/4) (fun _ => -γ)
    (fun _ => Real.pi/4) (fun _ => -ξ)
  rw [mean,mean,add_sub_add_left_eq_sub,count] at h
  simp only [sub_self,abs_zero,mul_zero,zero_add,show -γ - -ξ = -(γ-ξ) by ring,abs_neg,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_one,one_mul] at h
  unfold value
  refine h.trans_eq ?_
  ring

/-- Mesh error uniform over every possible input formula. -/
theorem cover (A : E3Instance n) (hd : 0 < D) (hN : 0 < N) {γ : ℝ}
    (hγ : |γ| ≤ width D) :
    ∃ i : Fin (N+1), value A γ ≤ value A (sample D i) + 4 * (A.numEquations:ℝ)^2 / N := by
  have hw : 0 < width D := by unfold width; positivity
  obtain ⟨hl,hr⟩ := abs_le.mp hγ
  obtain ⟨i,hi⟩ := point_close hN (show 0 < 2 * width D by positivity)
    (x := γ + width D) ⟨by linarith,by linarith⟩
  have hd' : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ D from hd))
  have hw' : width D ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : |γ - sample D i| ≤ 2 / N := by
    rw [translated,show γ - (point (2 * width D) i - width D) = γ + width D - point (2 * width D) i by ring]
    exact hi.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  refine ⟨i,sub_le_iff_le_add'.mp ?_⟩
  exact (le_abs_self _).trans ((lip A γ _).trans
    ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)))

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
