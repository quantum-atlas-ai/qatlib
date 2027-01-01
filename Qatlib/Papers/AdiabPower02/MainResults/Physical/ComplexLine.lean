/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.MidpointLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both quadratures lie near the same real ground direction

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tracking

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
variable {T : ℝ}

variable {A : Matrix (Reg n) (Reg n) ℝ} {v : EuclideanSpace ℂ (Reg n)}

/-- Real quadrature of a register vector. -/
def realPart (v : EuclideanSpace ℂ (Reg n)) := fun x => (v x).re

/-- Imaginary quadrature of a register vector. -/
def imagPart (v : EuclideanSpace ℂ (Reg n)) := fun x => (v x).im

/-- Pythagoras for the two real vectors. -/
theorem quadratures (v : EuclideanSpace ℂ (Reg n)) :
    ‖v‖^2 = realPart v ⬝ᵥ realPart v + imagPart v ⬝ᵥ imagPart v := by
  rw [PiLp.norm_sq_eq_of_L2,dotProduct,dotProduct,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.sq_norm,Complex.normSq_apply]; rfl

/-- A complex eigenvector at a real energy yields two real eigenvectors. -/
theorem parts {E : ℝ} (he : lift A v = E • v) :
    A *ᵥ realPart v = E • realPart v ∧ A *ᵥ imagPart v = E • imagPart v := by
  have hc (x : Reg n) : ((liftReal A) *ᵥ v.ofLp) x = E • v x :=
    congrArg (fun z : EuclideanSpace ℂ (Reg n) => z x) he
  constructor
  · funext x
    simpa [liftReal,mulVec_apply_eq_sum,Complex.re_sum,Complex.real_smul,realPart] using
      congrArg Complex.re (hc x)
  · funext x
    simpa [liftReal,mulVec_apply_eq_sum,Complex.im_sum,Complex.real_smul,imagPart] using
      congrArg Complex.im (hc x)

/-- Use both real overlaps as the components of a single complex scalar. -/
def coefficient (w : Reg n → ℝ) (v : EuclideanSpace ℂ (Reg n)) : ℂ :=
  ⟨w ⬝ᵥ realPart v, w ⬝ᵥ imagPart v⟩

/-- A complex ground vector is close to some scalar multiple of the trial
state. No assumption on the phase or on reality of the dynamics is made. -/
theorem ground_distance (h : Separated f) (ha : Aligned f)
    (he : lift (field f (1/2)) v = bottom f (1/2) • v) :
    ∃ z : ℂ, ‖v - z • ket (Hamming.vector n (1/2))‖ ≤ 32 * remainder n * ‖v‖ := by
  let w := Crossing.trialVector n (1/2)
  let z := coefficient w v
  have hs : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hw : w ⬝ᵥ w = 1 := Crossing.trial_unit n hs
  have hg : bottom f (1/2) < upper f (1/2) := by
    linarith [h (1/2) ⟨by norm_num,le_rfl⟩]
  have hc (x : Reg n) : Hamming.vector n (1/2) x = (w x:ℂ) :=
    (Crossing.coordinate _ _).symm
  simp only [one_div] at hc
  have hr : realPart (v - z • ket (Hamming.vector n (1/2))) =
      realPart v - (w ⬝ᵥ realPart v) • w := by
    funext x
    simp [realPart,z,coefficient,ket,hc]
  have hi : imagPart (v - z • ket (Hamming.vector n (1/2))) =
      imagPart v - (w ⬝ᵥ imagPart v) • w := by
    funext x
    simp [imagPart,z,coefficient,ket,hc]
  refine ⟨z,le_of_sq_le_sq ?_ (by unfold remainder; positivity)⟩
  rw [quadratures,hr,hi,mul_pow,quadratures,mul_add]
  have hd := parts he
  exact add_le_add (Line.angle (field_hermitian _ _) hg w hw ha _ hd.1)
    (Line.angle (field_hermitian _ _) hg w hw ha _ hd.2)

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
