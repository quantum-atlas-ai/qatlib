/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ExcitedSpace
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform early isolation for the single negative corner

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


namespace Early

open ProductState

/-- The identity-path cost counts the same set of occupied positions. -/
theorem standard (n : ℕ) : cost (Equiv.refl (Bits n)) = weightPot := by
  funext x
  rw [← Hamming.cost_eq,IndependentRegister.cost,cost,Equiv.refl_symm,
    Equiv.refl_apply,weight,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp

/-- Exact change in the quadratic form, on arbitrary real vectors. -/
theorem reduction (s : ℝ) (u : Reg n → ℝ) :
    qform (field perturbedPot s) u = qform (model (Equiv.refl (Bits n)) s) u -
      s * ((n:ℝ)+1) * u (allOnes n)^2 := by
  rw [model,standard,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,
    qform,qform,dotProduct,dotProduct,← Finset.sum_sub_distrib]
  symm
  rw [Finset.sum_eq_single (allOnes n)]
  · rw [field_action,field_action]
    have h := Crossing.difference (allOnes n)
    rw [ite_eq_left rfl] at h
    rw [show perturbedPot (allOnes n) = -((n:ℝ)+1) + weightPot (allOnes n)
      by linarith]
    ring
  · intro x _ hx
    rw [field_action,field_action,perturbedPot_of_ne hx,sub_self]
  · simp

/-- The marked point can only lower the lowest level. -/
theorem ground_le (n : ℕ) (hs : 0 ≤ s) :
    bottom (perturbedPot (n := n)) s ≤ n * base s := by
  rw [← first n hs]
  refine le_trans (low_compare (field_hermitian _ _) (field_hermitian _ _) 0 ?_)
    (by rw [add_zero]; exact le_rfl)
  intro u
  rw [reduction,zero_mul,add_zero]
  exact sub_le_self _ (by positivity)

/-- Uniformly in the first half of the path, the second level stays above
even the unperturbed ground energy plus a fixed constant. -/
theorem second_ge (hn : 100 ≤ n) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    n * base s + 1/32 ≤ upper (perturbedPot (n := n)) s := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨u,hu,hp,he⟩ := plane_trial (field_hermitian (perturbedPot (n := n)) s)
    (wave s (origin n))
  apply le_of_mul_le_mul_right _ hp
  rw [reduction] at he
  have hsplit : 1/2 ≤ splitSize s := by
    nlinarith [split_pos s,split_sq s,sq_nonneg (s-1/2)]
  have h1 := price hs.1 u hu
  have h2 := defect hn hs u hu
  unfold costAbove at h1 h2
  unfold upper
  linarith [mul_le_mul_of_nonneg_right hsplit hp.le]

/-- A constant spectral gap in the actual full complex register. -/
theorem isolation [NeZero n] (hn : 100 ≤ n) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    1/32 ≤ Levels.separation (Crossing.hermitian (perturbedPot (n := n)) s) := by
  rw [Crossing.separation]
  linarith [ground_le n hs.1,second_ge hn hs]

end Early

end Qatlib.Papers.AdiabPower02.MainResults.Physical
