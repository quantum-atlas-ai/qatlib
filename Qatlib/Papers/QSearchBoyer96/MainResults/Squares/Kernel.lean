/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.CountedPhaseReflection

@[expose] public section

/-!
# Mass at the desired square-root label, including exact phase alignment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

/-- A translation of the target label to zero. -/
theorem translate (hP : 0 < P) (x : ℝ) (z : Fin P) :
    qpeKernel P x z = qpeKernel P (x-z.val/(P:ℝ)) ⟨0,hP⟩ := by
  rw [(offgrid_phase_kernel_formula P x z hP).2.1,
    (offgrid_phase_kernel_formula P _ ⟨0,hP⟩ hP).2.1]
  simp only [Nat.cast_zero,Complex.ofReal_zero,Complex.ofReal_sub,Complex.ofReal_div,
    zero_div,sub_zero]

/-- A single bin captures at least one minus the squared phase discrepancy
divided by three. The bound is exact at an integral frequency. -/
theorem bin (hP : 0 < P) (x : ℝ) (z : Fin P) :
    1 - (pi * ((P:ℝ)*x - z.val))^2/3 ≤ ‖qpeKernel P x z‖^2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  rw [translate hP x z,show (P:ℝ)*x - z.val = P*(x-z.val/(P:ℝ)) by field_simp]
  by_cases h : x-z.val/(P:ℝ) = 0
  · rw [h,qpeKernel_zero_distance P hP 0 (by norm_num [phaseDistance])]
    simp [Ket]
  exact Doubling.kernel_zero hP h

/-- At a positive target frequency b the conjugate peak supplies the
same guarantee on label P-b, without a loss of one half in success. -/
theorem reflected_bin (hP : 0 < P) (x : ℝ) (b : ℕ) (w : Fin P) (hw : w.val = P-b)
    (hb : b ≤ P) :
    1 - (pi * ((P:ℝ)*x - b))^2/3 ≤ ‖qpeKernel P (-x) w‖^2 := by
  have hi := bin hP (-x+((1:ℤ):ℝ)) w
  rw [qpeKernel_int_add,hw,Nat.cast_sub hb,Int.cast_one] at hi
  rwa [show (P:ℝ)*(-x+1)-(P-b:ℝ) = -((P:ℝ)*x-b) by ring,mul_neg,neg_sq] at hi

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
