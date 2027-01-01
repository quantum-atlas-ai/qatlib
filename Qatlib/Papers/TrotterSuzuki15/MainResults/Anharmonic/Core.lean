/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.FiniteMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of finite graph data by the target unitary group
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


namespace EvenPower
variable {d l : ℕ} {C : ℝ}


/-- The operator P²+X^(2d) on one-mode Schwartz space. -/
def energyOp (d : ℕ) := ham (position (0:Fin 1)) (momentum 0) d

/-- The normalization in the equation for the sum generator. -/
theorem generator_eq (d : ℕ) :
    (generators (2*d)).sum = (-Complex.I/2) • energyOp d := by
  rw [sum_generators,energyOp,ham,pow_two]

/-- Finite graph core condition for the specified physical
realization. A vector with l successive scaled generator images
can be approximated simultaneously with those images by a
Schwartz vector and its polynomial powers. -/
def GraphCore (d l : ℕ) (U : ℝ → Gate (Hilbert 1)) :=
  ∀ z : ℕ → Hilbert 1, (∀ j : ℕ, j < l →
    HasDerivAt (fun u => U u (z j)) ((-Complex.I/2) • z (j+1)) 0) →
    ∀ η : ℝ, 0 < η → ∃ w : Wave 1,
      ∀ j : ℕ, j ≤ l → dist (inclusion 1 ((energyOp d^j) w)) (z j) < η

/-- The shape of the derivative on Schwartz inputs. -/
theorem energy_origin (hu : Solves (generators (2*d)).sum U) (v : Wave 1) :
    HasDerivAt (fun u => U u (inclusion 1 v)) ((-Complex.I/2) • inclusion 1 (energyOp d v)) 0 := by
  have hh := hu.2.2 v
  rwa [generator_eq,LinearMap.smul_apply,map_smul] at hh

/-- The successive powers applied before the evolution provide
successive scaled generator images after evolution. This uses
the group identity without assuming the evolved state is smooth. -/
theorem energy_chain (hu : Solves (generators (2*d)).sum U)
    (v : Wave 1) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun u => U u (U t (inclusion 1 ((energyOp d^j) v))))
      ((-Complex.I/2) • U t (inclusion 1 ((energyOp d^(j+1)) v))) 0 := by
  let L := ((U t).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hh := L.hasFDerivAt.comp_hasDerivAt _ (energy_origin hu ((energyOp d^j) v))
  change HasDerivAt (fun u => U t (U u (inclusion 1 ((energyOp d^j) v))))
    (U t ((-Complex.I/2) • inclusion 1 (energyOp d ((energyOp d^j) v)))) 0 at hh
  have he (u : ℝ) (w : Hilbert 1) : U t (U u w) = U u (U t w) := by
    rw [← hu.2.1,← hu.2.1,add_comm]
  rw [pow_succ',Module.End.mul_apply]
  simpa only [he,map_smul] using hh

/-- A Schwartz image at a single time suffices to commute
every power on that input at that time. -/
theorem power_image (hu : Solves (generators (2*d)).sum U)
    {v w : Wave 1} (hw : U t (inclusion 1 v) = inclusion 1 w) (j : ℕ) :
    U t (inclusion 1 ((energyOp d^j) v)) = inclusion 1 ((energyOp d^j) w) := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    have hh := energy_chain hu v t j
    rw [ih] at hh
    have he := hh.unique (energy_origin hu ((energyOp d^j) w))
    have hn : (-Complex.I/2) ≠ 0 := by exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    rw [pow_succ',Module.End.mul_apply] at he
    exact smul_right_injective _ hn he

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
