/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary phase gates and uniform norm estimates on compact packets
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- Multiplication by a smooth unit phase on the real line. -/
def phasor (φ : ℝ → ℝ) (x : ℝ) := Complex.exp ((φ x : ℂ) * Complex.I)

/-- The phase has modulus one. -/
theorem phasor_norm (φ : ℝ → ℝ) (x : ℝ) : ‖phasor φ x‖ = 1 := by
  simp [phasor,Complex.norm_exp]

/-- Smoothness of the pointwise phase. -/
theorem phasor_smooth {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (phasor φ) := by
  have hp : ContDiff ℝ ∞ (fun x => (φ x:ℂ)) := Complex.ofRealCLM.contDiff.comp h
  exact (hp.mul (contDiff_const (c := Complex.I))).cexp

/-- Opposite phases cancel pointwise. -/
theorem phasor_cancel (φ : ℝ → ℝ) (x : ℝ) : phasor (-φ) x * phasor φ x = 1 := by
  simp [phasor,← Complex.exp_add]

/-- Multiplication by a unit phase defines a surjective isometry
of the common smooth domain. -/
def phase (φ : ℝ → ℝ) (h : ContDiff ℝ ∞ φ) : Gate Packet where
  toFun := multiply (phasor φ) (phasor_smooth h)
  invFun := multiply (phasor (-φ)) (phasor_smooth h.neg)
  left_inv := by
    intro v
    ext x
    rw [multiply_eval,multiply_eval,← mul_assoc,phasor_cancel,one_mul]
  right_inv := by
    intro v
    ext x
    rw [multiply_eval,multiply_eval,← mul_assoc,mul_comm (phasor φ x),phasor_cancel,one_mul]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := by
    intro v
    refine Packet.equal_norm fun x => ?_
    change ‖phasor φ x * v x‖ = ‖v x‖
    rw [norm_mul,phasor_norm,one_mul]

/-- Evaluation of a unitary phase. -/
@[simp] theorem phase_eval {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (v : Packet) (x : ℝ) :
    phase φ h v x = phasor φ x * v x := rfl

/-- The inverse phase uses the negative of the same function. -/
theorem phase_inverse {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (v : Packet) :
    (phase φ h).symm v = phase (-φ) h.neg v := rfl

/-- Multiplication by i times a given real potential. -/
def potential (V : ℝ → ℝ) (h : ContDiff ℝ ∞ V) : Operator Packet :=
  multiply (fun x => (V x : ℂ)*Complex.I) ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const)

/-- The skew potential acts pointwise. -/
@[simp] theorem potential_eval {V : ℝ → ℝ} (h : ContDiff ℝ ∞ V) (f : Packet) (x : ℝ) :
    potential V h f x = (V x : ℂ)*Complex.I*f x := rfl

/-- A small gauge phase stays close to the identity on every input,
uniformly in the location of the packet. -/
theorem phase_close {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) {δ : ℝ}
    (hd : 0 ≤ δ) (he : δ ≤ 1) (hb : ∀ x, |φ x| ≤ δ) (v : Packet) :
    ‖phase φ h v - v‖ ≤ 2*δ*‖v‖ := by
  refine Packet.dominated (by positivity) fun x => ?_
  have hm : ‖(φ x : ℂ)*Complex.I‖ ≤ δ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hb x
  have hp : ‖phasor φ x - 1‖ ≤ 2*δ :=
    (Complex.norm_exp_sub_one_le (hm.trans he)).trans (by gcongr)
  rw [sub_eval,phase_eval,← sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
