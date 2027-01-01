/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Forms
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.HarmonicDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical form comparison and conservation law
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}


/-- Twice the mixed energy form on one reference vector,
minus the form value of the test. -/
def mixed (z u v : Hilbert 1) :=
  2*RCLike.re (inner ℂ z v) - RCLike.re (inner ℂ u v)

/-- The mixed estimate survives graph approximation in its
first argument. -/
theorem Applied.mixed_le (h : Applied d z w) (hd : 0 < d) (g : Wave 1) :
    mixed z (inclusion 1 g) (inclusion 1 (energyOp 1 g)) ≤
      ‖z‖^2 + RCLike.re (inner ℂ z w) := by
  apply h.transfer (fun z w => mixed z (inclusion 1 g) (inclusion 1 (energyOp 1 g)) ≤
      ‖z‖^2 + RCLike.re (inner ℂ z w))
  · exact isClosed_le ((continuous_const.mul
        (RCLike.continuous_re.comp (continuous_fst.inner continuous_const))).sub continuous_const)
      ((continuous_fst.norm.pow 2).add (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)))
  exact fun f => form_mixed hd f g

/-- The unscaled harmonic energy pairing is bounded above by
the norm squared plus the even energy pairing whenever the
state belongs to both operator domains. -/
theorem comparison (h : Applied d z w) (hd : 0 < d) (hh : Applied 1 z v) :
    RCLike.re (inner ℂ z v) ≤ ‖z‖^2 + RCLike.re (inner ℂ z w) := by
  have he : mixed z z v ≤ ‖z‖^2 + RCLike.re (inner ℂ z w) := by
    apply hh.transfer (fun a b => mixed z a b ≤ ‖z‖^2 + RCLike.re (inner ℂ z w))
    · exact isClosed_le ((continuous_const.mul
          (RCLike.continuous_re.comp (continuous_const.inner continuous_snd))).sub
          (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd))) continuous_const
    exact h.mixed_le hd
  unfold mixed at he
  linarith

/-- Expectation with the physical factor one half. The second
argument is the graph image for the unscaled differential
operator P²+X^(2d). -/
def mean (z v : Hilbert 1) := RCLike.re (inner ℂ z v)/2

/-- The graph pairing is nonnegative. -/
theorem Applied.nonnegative (h : Applied d z v) : 0 ≤ mean z v := by
  apply h.transfer (fun a b => 0 ≤ mean a b)
  · exact isClosed_le continuous_const
      ((RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)).div_const _)
  intro f
  rw [mean,quadratic]
  positivity

/-- The harmonic form comparison on the physical domains,
including the source-independent factor one half. -/
theorem physical_order (h : Applied d z w) (hd : 0 < d) (hh : Applied 1 z v) :
    mean z v ≤ ‖z‖^2/2 + mean z w := by
  unfold mean
  linarith [comparison h hd hh]

/-- The expectation of the full Hamiltonian is conserved
exactly on the true trajectory of a smooth input. -/
theorem conserved (d : ℕ) (f : Wave 1) (t : ℝ) :
    mean (evolution d t (inclusion 1 f)) (evolution d t (inclusion 1 (energyOp d f))) =
      mean (inclusion 1 f) (inclusion 1 (energyOp d f)) := by
  rw [mean,LinearIsometryEquiv.inner_map_map,mean]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
