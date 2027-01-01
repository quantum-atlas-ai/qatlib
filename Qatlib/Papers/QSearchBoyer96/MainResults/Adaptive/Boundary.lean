/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Experiment
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict one-bin probability bound for the actual Fourier measurement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

private theorem exponential (x : ℝ) :
    Complex.exp (2*pi*Complex.I*(x:ℂ)) = 1 ↔ ∃ l : ℤ, x = (l:ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l,Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    rw [mul_comm (l:ℂ)] at hl
    exact mul_left_cancel₀ (by
      have hpi : (pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hl
  · rintro ⟨l,rfl⟩
    exact ⟨l,by rw [Complex.ofReal_intCast]; ring⟩

open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-- A Fourier label exactly one circular spacing away carries zero mass.
This removes the difference between the weak and strict phase tests. -/
theorem boundary (hP : 2 ≤ P) (x : ℝ) (z : Fin P)
    (h : phaseDistance x (z.val / (P:ℝ)) = 1/P) : qpeKernel P x z = 0 := by
  have hp : (1:ℝ) < P := by exact_mod_cast (show 1 < P from hP)
  have hp' : (0:ℝ) < P := by linarith
  let d := x - z.val/(P:ℝ)
  let c := ⌊d + 1/2⌋
  have he : |d - (c:ℝ)| = 1/P := h
  have hn : Complex.exp (2*pi*Complex.I*(d:ℂ)) - 1 ≠ 0 := by
    intro hz
    obtain ⟨l,hl⟩ := (exponential d).mp (sub_eq_zero.mp hz)
    have hk : |l-c| < (1:ℤ) := by
      have hh := he.trans_lt ((div_lt_one hp').mpr hp)
      rw [hl] at hh
      exact_mod_cast hh
    have hu : l = c := by
      have := abs_lt.mp hk
      omega
    rw [hl,hu,sub_self,abs_zero] at he
    exact (one_div_pos.mpr hp').ne he
  have hv : ∃ l : ℤ, (P:ℝ)*x = l := by
    rcases (abs_eq (one_div_pos.mpr hp').le).mp he with e|e
    · refine ⟨(P:ℤ)*c + z.val + 1,?_⟩
      unfold d at e
      field_simp at e
      push_cast
      linarith only [e]
    · refine ⟨(P:ℤ)*c + z.val - 1,?_⟩
      unfold d at e
      field_simp at e
      push_cast
      linarith only [e]
  have hq := qpeKernel_geometric_identity P x z (by omega)
  have hu := (exponential _).mpr hv
  rw [Complex.ofReal_mul] at hu
  unfold d at hn
  rw [Complex.ofReal_sub,Complex.ofReal_div] at hn
  rw [hu,sub_self] at hq
  have hh := (mul_eq_zero.mp hq).resolve_right hn
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (show P ≠ 0 by omega))

/-- The strict form of the one-bin event in the paper has the same
probability lower bound as the closed phase window. -/
theorem strict_window (hP : 2 ≤ P) (x : ℝ) :
    8/pi^2 ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin P =>
      phaseDistance x (z.val / (P:ℝ)) < 1/P), ‖qpeKernel P x z‖^2 := by
  refine (offgrid_phase_window_probability P x hP).trans_eq ?_
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rcases lt_trichotomy (phaseDistance x (z.val / (P:ℝ))) (1/P) with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left h]
  · simp [boundary hP x z h]
  · rw [ite_eq_right (not_le_of_gt h),ite_eq_right (not_lt_of_ge h.le)]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
