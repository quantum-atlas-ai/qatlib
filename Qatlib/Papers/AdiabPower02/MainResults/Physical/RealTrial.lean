/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RealField
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized real trial in the unperturbed eigenspace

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


namespace Crossing

/-- The product ground state in real coordinates. -/
def trialVector (n : ℕ) (s : ℝ) (x : Reg n) :=
  ∏ i, if x i then IndependentBit.oneAmplitude s else IndependentBit.zeroAmplitude s

/-- Coordinatewise lift of the product state. -/
theorem coordinate (s : ℝ) (x : Reg n) :
    (trialVector n s x : ℂ) = Hamming.vector n s x := by
  simp [trialVector, Hamming.vector, Hamming.coordinates, ZeroStr,
    IndependentBit.lowerState, apply_ite Complex.ofReal]

/-- Its real squared mass is exactly one. -/
theorem trial_unit (n : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    trialVector n s ⬝ᵥ trialVector n s = 1 := by
  have hu : Normalized (Hamming.vector n s) := Hamming.normalized (ZeroStr n) hs
  unfold Normalized at hu
  simp only [← coordinate, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hu
  simpa only [dotProduct, sq] using hu

/-- A real matrix row acting on the trial is the same row of the lifted operator. -/
theorem lifted_action (f : Reg n → ℝ) (s : ℝ) (x : Reg n) :
    ((field f s *ᵥ trialVector n s) x : ℂ) =
      (Hamming.path f s *ᵥ Hamming.vector n s) x := by
  rw [path_eq]
  simp only [mulVec_apply_eq_sum, liftReal, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sum, Complex.ofReal_mul, coordinate]

/-- The physical Hamming vector has unperturbed energy n times the lower bit energy. -/
theorem trial_action (hs : s ∈ Icc (0:ℝ) 1) :
    field (weightPot (n := n)) s *ᵥ trialVector n s =
      ((n:ℝ) * lam0 s) • trialVector n s := by
  have eq := Hamming.eigenpair (ZeroStr n) hs
  rw [show IndependentRegister.cost (n := n) = weightPot from funext Hamming.cost_eq] at eq
  have he : Hamming.energy s (ZeroStr n) = n * lam0 s := tensorEigen_zero _ _ _
  rw [he] at eq
  funext x
  apply Complex.ofReal_injective
  rw [lifted_action]
  change ((Hamming.path _ s *ᵥ (fun i => Hamming.frame n s i (ZeroStr n))) x) = _
  rw [eq]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, coordinate, Hamming.vector]

/-- The exact row residual of the true perturbed Hamiltonian. -/
theorem residual (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : Reg n) :
    (field f s *ᵥ trialVector n s - ((n:ℝ) * lam0 s) • trialVector n s) x =
      s * (f x - weightPot x) * trialVector n s x := by
  rw [← trial_action hs, Pi.sub_apply, field_action, field_action]
  ring

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
