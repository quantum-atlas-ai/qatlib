/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Product
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Limit

@[expose] public section

/-!
# Continuous readout of the product formula
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

variable {H : ℝ → (E →L[ℂ] E)}

omit [CompleteSpace E] in
/-- The energy of the ket obtained by a fixed input and a variable
linear evolution depends continuously on the operator. -/
theorem word_continuous (B : E →L[ℂ] E) (v : E) :
    Continuous (fun W : E →L[ℂ] E => energy B (W v)) := by
  have h : Continuous (fun W : E →L[ℂ] E => W v) := by fun_prop
  exact energy_continuous.comp (continuous_const.prodMk h)

/-- At fixed runtime, increasingly fine pulse schedules recover the
mean final energy of the exact evolution. -/
theorem pulse_energy {A B : E →L[ℂ] E} (ha : IsSelfAdjoint A)
    (hb : IsSelfAdjoint B) (τ : ℝ) (v : E) :
    Tendsto (fun p : ℕ => energy B (pulses A B τ (p : ℝ)⁻¹ p v)) atTop
      (𝓝 (energy B (U (line A B) τ 1 v))) :=
  ((word_continuous B v).tendsto _).comp (trotter_limit τ ha hb)

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
