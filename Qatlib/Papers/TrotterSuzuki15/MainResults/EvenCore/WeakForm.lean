/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.PhysicalCutoff
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Natural weak form domain of the physical even oscillator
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
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- The weak action of a symmetric observable on the physical
Schwartz test space. Only the image is required to be in L². -/
def Weak (A : Operator (Wave 1)) (z w : Hilbert 1) :=
  ∀ g : Wave 1, inner ℂ w (inclusion 1 g) = inner ℂ z (inclusion 1 (A g))

/-- Membership in the natural quadratic form domain, with
the momentum and position-power images explicit. -/
def Form (d : ℕ) (z p x : Hilbert 1) := Weak P₁ z p ∧ Weak (X₁^d) z x

/-- On the common smooth domain both weak images are given
by the concrete Schwartz operations. -/
theorem form_smooth (d : ℕ) (f : Wave 1) :
    Form d (inclusion 1 f) (inclusion 1 (P₁ f)) (inclusion 1 ((X₁^d) f)) :=
  ⟨fun g => (symmetry ((canonical 1).momentum 0) f g).symm,
    fun g => (symmetric_power ((canonical 1).position 0) d f g).symm⟩

/-- Weak images are unique by density. -/
theorem Weak.unique {A : Operator (Wave 1)} (h : Weak A z w) (h' : Weak A z u) :
    w = u := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine norm_from_dense (Coupled.Schrodinger.dense 1) le_rfl fun f => ?_
  rw [inner_sub_left,h,h',sub_self,norm_zero,zero_mul]

/-- Both component images of the same state are unique. -/
theorem Form.unique (h : Form d z p x') (h' : Form d z u v) :
    p = u ∧ x' = v := ⟨h.1.unique h'.1,h.2.unique h'.2⟩

/-- The natural form domain is stable under subtraction. -/
theorem Form.sub (h : Form d z p x') (h' : Form d w u v) :
    Form d (z-w) (p-u) (x'-v) := by
  constructor
  · intro g
    rw [inner_sub_left,inner_sub_left,h.1,h'.1]
  intro g
  rw [inner_sub_left,inner_sub_left,h.2,h'.2]

/-- Physical state and the two form components with their
Hilbert direct sum norm. -/
abbrev Triple := PiLp 2 (fun _ : Fin 3 => Hilbert 1)

/-- Encode the form data in the direct sum. -/
def triple (z p x : Hilbert 1) : Triple := WithLp.toLp 2 ![z,p,x]

/-- The joint graph of the first-order momentum and the d-th
position power on smooth states. -/
def joint (d : ℕ) : Wave 1 →ₗ[ℂ] Triple where
  toFun f := triple (inclusion 1 f) (inclusion 1 (P₁ f)) (inclusion 1 ((X₁^d) f))
  map_add' f g := by
    ext i
    fin_cases i <;> simp [triple]
  map_smul' c f := by
    ext i
    fin_cases i <;> simp [triple]

/-- Pairing with a joint test encodes the shifted second-order
Hamiltonian on the state component. -/
theorem Form.joint_pair {a : Triple} (h : Form d (a 0) (a 1) (a 2)) (f : Wave 1) :
    inner ℂ a (joint d f) = inner ℂ (a 0) (inclusion 1 (shiftedWave d f)) := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change inner ℂ (a 0) (inclusion 1 f) + inner ℂ (a 1) (inclusion 1 (P₁ f)) +
    inner ℂ (a 2) (inclusion 1 ((X₁^d) f)) = _
  rw [h.1,h.2,shiftedWave,LinearMap.add_apply,Module.End.one_apply,energyOp,ham,
    two_mul,pow_add,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    map_add,map_add,inner_add_right,inner_add_right,add_assoc]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
