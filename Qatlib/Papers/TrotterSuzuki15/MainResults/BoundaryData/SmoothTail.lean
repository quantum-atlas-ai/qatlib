/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Cancellation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A smooth outgoing tail on the reflected line
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


/-- Cut off the outgoing model away from the singularity.
The transition lies entirely between one and two. -/
def outgoing (a s : ℝ) : ℂ := Real.smoothTransition (s-1) * carrier a s

/-- The cutoff wave vanishes on a neighborhood of any point
below one, including the origin and the negative half-line. -/
theorem outgoing_zero (a : ℝ) (hs : s < 1) :
    outgoing a =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
  filter_upwards [Iio_mem_nhds hs] with x hx
  rw [outgoing,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hx)),
    Complex.ofReal_zero,zero_mul]

/-- On the tail all derivatives agree locally with those
of the uncut oscillation. -/
theorem outgoing_tail (a : ℝ) (hs : 2 < s) : outgoing a =ᶠ[𝓝 s] carrier a := by
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have h : 2 < x := hx
  rw [outgoing,Real.smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one,one_mul]

/-- Smoothness of the outgoing carrier at every positive point. -/
theorem carrier_smooth (a : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ (carrier a) s := by
  unfold carrier phase
  have hp (b : ℝ) : ContDiffAt ℝ ∞ (fun x : ℝ => x^b) s :=
    contDiffAt_id.rpow_const_of_ne hs.ne'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp s (hp _)).mul
    ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s
      ((hp _).div_const _))).cexp)

/-- The cutoff wave is smooth on the entire line. No decay
of all its derivatives is asserted. -/
theorem outgoing_smooth (a : ℝ) : ContDiff ℝ ∞ (outgoing a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x 1 with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (outgoing_zero a h)
  have hc : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition (y-1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hc.contDiffAt).mul
    (carrier_smooth a (zero_lt_one.trans_le h))

/-- The differential expression is continuous on any smooth
complex wave. -/
theorem continuous_image {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (q : ℕ) :
    Continuous (image q f) := by
  have he := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2
  exact he.continuous.neg.sub ((Complex.continuous_ofReal.pow _).mul hf.continuous)

/-- Local agreement transfers to the second-order expression. -/
theorem image_eq {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 s] g) (q : ℕ) : image q f s = image q g s := by
  rw [image,image,h.deriv.deriv.eq_of_nhds,h.eq_of_nhds]

/-- Both the wave and its Hamiltonian image vanish on the
left half-line. -/
theorem vanishing (a : ℝ) (q : ℕ) (hs : s < 1) :
    outgoing a s = 0 ∧ deriv (outgoing a) s = 0 ∧ image q (outgoing a) s = 0 := by
  have h := outgoing_zero a hs
  exact ⟨h.eq_of_nhds,by rw [h.deriv.eq_of_nhds,deriv_const],
    by rw [image_eq h];simp [image]⟩

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
