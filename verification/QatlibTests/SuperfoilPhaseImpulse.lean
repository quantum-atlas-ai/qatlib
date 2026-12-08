module

import Qatlib.Papers.SuperfoilLift19.LiftForce.WallImpulse
import Qatlib.Papers.SuperfoilLift19.QuantumCirc.TopologicalWinding

/-! Consumer check for the orientation of the phase winding around a single zero. -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.SuperfoilPhaseImpulse

open Qatlib.Papers.SuperfoilLift19.QuantumCirc
open Qatlib.Papers.SuperfoilLift19.QuantumCirc
open Qatlib.Papers.SuperfoilLift19.LiftForce
open scoped unitInterval

/-- The basepoint at one belongs to the punctured plane for the identity wave. -/
private def base : NonzeroRegion (id : ℂ → ℂ) := ⟨1, one_ne_zero⟩

/-- One counterclockwise turn of the identity wave about its zero. -/
private noncomputable def vortexLoop : Path base base where
  toFun t := ⟨phaseFactor ((2 * Real.pi) * t), by
    change phaseFactor _ ≠ 0
    exact Complex.exp_ne_zero _⟩
  continuous_toFun := ((continuous_phaseFactor.comp
    (continuous_const.mul continuous_subtype_val)).subtype_mk
      (fun _ => Complex.exp_ne_zero _))
  source' := by
    apply Subtype.ext
    simp [base, phaseFactor]
  target' := by
    apply Subtype.ext
    simp [base, phaseFactor]

example : waveWinding continuous_id.continuousOn vortexLoop = 1 := by
  let θ : C(I, ℝ) := ⟨fun t => (2 * Real.pi) * t,
    continuous_const.mul continuous_subtype_val⟩
  have h := phase_increment_eq_wave_winding continuous_id.continuousOn vortexLoop θ (fun t => by
    have hval : (vortexLoop t : ℂ) = phaseFactor ((2 * Real.pi) * (t : ℝ)) := by
      simp only [vortexLoop, Path.coe_mk_mk]
    have hθ : θ t = (2 * Real.pi) * (t : ℝ) := rfl
    rw [id_eq, hval, hθ, phase_factor_norm, Complex.ofReal_one, one_mul])
  have h' : 2 * Real.pi * (1 : ℝ) =
      2 * Real.pi * (waveWinding continuous_id.continuousOn vortexLoop : ℝ) := by
    simpa [θ] using h
  have hcast : (waveWinding continuous_id.continuousOn vortexLoop : ℝ) = (1 : ℝ) :=
    (mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) h').symm
  exact_mod_cast hcast

end QatlibTests.SuperfoilPhaseImpulse
