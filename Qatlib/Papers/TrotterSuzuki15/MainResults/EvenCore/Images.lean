/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Bridge
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weak powers of the physical generator from the unitary derivative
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


/-- Weak relations for a finite list of successive images
under the Hamiltonian, tested against Schwartz vectors. -/
def Images (d n : ℕ) (z : ℕ → Hilbert 1) :=
  ∀ j : ℕ, j < n → ∀ v : Wave 1,
    inner ℂ (z (j+1)) (inclusion 1 v) = inner ℂ (z j) (inclusion 1 (energyOp d v))

/-- Differentiating the invariant pairing supplies the weak
relations even if the target group is not known to preserve
the Schwartz domain. -/
theorem image_pair (hu : Solves (generators (2*d)).sum U)
    {u w : Hilbert 1} (hd : HasDerivAt (fun t => U t u) ((-Complex.I/2) • w) 0)
    (v : Wave 1) :
    inner ℂ w (inclusion 1 v) = inner ℂ u (inclusion 1 (energyOp d v)) := by
  have hh := hd.inner ℂ (energy_origin hu v)
  simp only [hu.1,LinearIsometryEquiv.inner_map_map] at hh
  have he := hh.unique (hasDerivAt_const 0 _)
  have hn : (-Complex.I/2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero
  have hc : starRingEnd ℂ (-Complex.I/2) = -(-Complex.I/2) := by
    simp [map_ofNat]
    ring
  rw [inner_smul_right,inner_smul_left,hc,neg_mul,← sub_eq_add_neg,← mul_sub] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).symm

/-- Applying the shift once to all images loses one available
power in the chain. -/
theorem Images.next (h : Images d (n+1) z) :
    Images d n (fun j => z j + z (j+1)) := by
  intro j hj v
  rw [inner_add_left,inner_add_left,h j (by omega),h (j+1) (by omega)]

/-- Pairing a finite generator chain against the shifted
power is represented by a single ambient vector. -/
theorem Images.represent (h : Images d n z) :
    ∃ w : Hilbert 1, ∀ v : Wave 1,
      inner ℂ (z 0) (inclusion 1 ((shiftedWave d ^ n) v)) = inner ℂ w (inclusion 1 v) := by
  induction n generalizing z with
  | zero => exact ⟨z 0,fun v => by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih h.next
    refine ⟨w,fun v => ?_⟩
    rw [← hw,pow_succ',Module.End.mul_apply]
    generalize (shiftedWave d ^ n) v = f
    rw [shiftedWave,LinearMap.add_apply,Module.End.one_apply,map_add,inner_add_right,
      inner_add_left,h 0 (by omega)]

/-- Moving any available energy power to the test vector. -/
theorem Images.pair (h : Images d n z) {j : ℕ} (hj : j ≤ n) (v : Wave 1) :
    inner ℂ (z j) (inclusion 1 v) =
      inner ℂ (z 0) (inclusion 1 ((energyOp d ^ j) v)) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [h j hj,ih (by omega),pow_succ,Module.End.mul_apply]

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
