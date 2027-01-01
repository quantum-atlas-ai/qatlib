/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Law
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Modes
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact phase laws of the dephasing semigroup
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

/-- Probability distribution of the parity of a Poisson jump count. -/
def parity (a : ℝ) (ha : 0 ≤ a) : Law Bool where
  mass b := if b then (1-Real.exp (-2*a))/2 else (1+Real.exp (-2*a))/2
  nonneg b := by
    have he : Real.exp (-2*a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ha])
    cases b
    · exact div_nonneg (add_nonneg zero_le_one (Real.exp_pos _).le) zero_le_two
    · exact div_nonneg (sub_nonneg.mpr he) zero_le_two
  normalized := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true,ite_true,ite_false]
    ring

/-- One actual phase sign or the bypass, selected by a classical bit. -/
def applyBit (b : Bool) (x : ℝ) := if b then x else 1

theorem applyBit_mul (b : Bool) (x y : ℝ) :
    applyBit b x * applyBit b y = applyBit b (x*y) := by cases b <;> simp [applyBit]

theorem mean_sign {a x : ℝ} (ha : 0 ≤ a) (hx : |x| = 1) :
    (parity a ha).mean (fun b => applyBit b x) = Real.exp (a*(x-1)) := by
  rw [Law.mean,Fintype.sum_bool]
  simp only [parity,applyBit,Bool.false_eq_true,ite_true,ite_false]
  have hs : x^2 = 1 := by rw [←sq_abs,hx,one_pow]
  rcases sq_eq_one_iff.mp hs with he|he
  · rw [he,sub_self,mul_zero,Real.exp_zero]
    ring
  · rw [he,show a*(-1-1) = -2*a by ring]
    ring

/-- One coin for each input string, with no small-time assumption. -/
def coin (m : ℕ) (t : ℝ) (ht : 0 ≤ t) := parity (t/m) (div_nonneg ht (Nat.cast_nonneg _))

variable [Fintype W]

/-- Accumulated sign on a data basis state for one record of jump parities. -/
def signs (s : Fin m → SignCube W) (b : Reg m) (i : Fin (dim W)) :=
  ∏ p, applyBit (b p) (phase (s p) i)

theorem exp_product (s : Fin m → SignCube W) (hm : 0 < m) (t : ℝ) (i j : Fin (dim W)) :
    (∏ p, Real.exp ((t/m)*(mode (s p) i j-1))) = Real.exp (t*(average s i j-1)) := by
  rw [← Real.exp_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,average]
  congr 1
  field_simp

/-- The sign correlations of independent parity bits reproduce the
complete flow multiplier on every coherence. -/
theorem exact_mean (s : Fin m → SignCube W) (hm : 0 < m) (ht : 0 ≤ t)
    (i j : Fin (dim W)) :
    (Law.bundle (fun _ : Fin m => coin m t ht)).mean (fun b => signs s b i * signs s b j) =
      Real.exp (t*(average s i j-1)) := by
  let f := fun p b => applyBit b (mode (s p) i j)
  refine (Law.mean_congr _ (g:=fun b => ∏ p, f p (b p)) ?_).trans ?_
  · intro b
    simp only [signs,←Finset.prod_mul_distrib,applyBit_mul,f,mode]
  · rw [Law.bundle_mean (f:=f),← exp_product s hm]
    exact Finset.prod_congr rfl fun p _ => mean_sign _ (mode_abs _ _ _)

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
