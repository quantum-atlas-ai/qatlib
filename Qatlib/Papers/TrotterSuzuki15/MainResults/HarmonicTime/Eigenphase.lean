/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.TargetSeparation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Transport
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical harmonic spectrum with its full-turn phase
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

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
open EvenCore.Population
open scoped Real

/-- Generator eigenvalue at level j, including the ground-state phase. -/
def frequency (j : ℕ) : ℂ := (-Complex.I/2) * ((2*(j:ℝ)+1:ℝ):ℂ)

/-- The exact action of the physical Hamiltonian on every
normalized number mode, for all real times. -/
theorem eigenphase (j : ℕ) (t : ℝ) :
    evolution 1 t (inclusion 1 (mode j)) =
      Complex.exp ((t:ℂ)*frequency j) • inclusion 1 (mode j) := by
  let v := inclusion 1 (mode j)
  let F := fun s => evolution 1 s v
  let a := frequency j
  have hd (s : ℝ) : HasDerivAt F (a • F s) s := by
    have he := target_velocity (solves 1) (mode j) s
    rw [generator_eq,LinearMap.smul_apply,(number_mode j).2,
      map_smul,map_smul,map_smul,map_smul,← mul_smul] at he
    exact he
  let G := fun s : ℝ => Complex.exp ((s:ℂ)*(-a)) • F s
  have hz (s : ℝ) : HasDerivAt G 0 s := by
    have hx := (((hasDerivAt_id' s).ofReal_comp.mul_const (-a)).cexp).smul (hd s)
    simpa only [G,Complex.ofReal_one,one_mul,mul_neg,neg_smul,smul_smul,neg_add_cancel,
      add_neg_cancel] using! hx
  have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  change F t = Complex.exp ((t:ℂ)*a) • v
  have h₀ : G 0 = v := by
    simp only [G,F,(solves 1).1,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  calc
    F t = Complex.exp ((t:ℂ)*a) • G t := by
      simp only [G,smul_smul,← Complex.exp_add,mul_neg,add_neg_cancel,
        Complex.exp_zero,one_smul]
    _ = _ := by rw [he,h₀]

/-- A full turn changes the sign of every state. -/
theorem full_turn (z : Hilbert 1) : evolution 1 (2*π) z = -z := by
  let J : Gate (Hilbert 1) := LinearIsometryEquiv.neg ℂ
  have he : evolution 1 (2*π) = J := by
    apply BoundaryData.Support.same_on_modes
    intro j
    rw [eigenphase]
    have hp : ((2*π:ℝ):ℂ)*frequency j = (-((j:ℂ)))*(2*π*Complex.I) + -(π*Complex.I) := by
      unfold frequency
      push_cast
      ring
    rw [hp,neg_mul,Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,
      inv_one,one_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,neg_one_smul]
    rfl
  rw [he]
  rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
