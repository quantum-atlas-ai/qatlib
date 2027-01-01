/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Weights
public import Qatlib.Papers.QCounting98.MainResults.Conditional.Loss
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A strict error bound for every individual data-register outcome
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N : ℕ}

/-- Uniformity within either class of data labels turns a branch bound
into the same bound conditional on each label of that class. -/
private theorem outcome (U : Preparation N) (F : Fin N → Bool)
    (S : Finset (Fin N)) (x : Fin N) (hx : x ∈ S)
    (he : ∀ i ∈ S, wave P U F i = wave P U F x)
    (h : (∑ i, loss P U F f i) < 2/5 * (∑ i ∈ S, weight P U F i)) :
    loss P U F f x < 2/5 * weight P U F x := by
  have hh : (∑ i ∈ S, loss P U F f i) ≤ ∑ i, loss P U F f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => measureProb_nonneg _ _)
  have hlo (i) (hi : i ∈ S) : loss P U F f i = loss P U F f x := by
    unfold loss
    rw [he i hi]
  have hwe (i) (hi : i ∈ S) : weight P U F i = weight P U F x := by
    unfold weight
    rw [he i hi]
  have hs := hh.trans_lt h
  rw [sum_congr rfl hlo, sum_congr rfl hwe, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (2/5 : ℝ)] at hs
  exact (mul_lt_mul_iff_right₀ (show 0 < (S.card : ℝ) by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩))).mp hs

/-- After observing any computational-basis data outcome, the conditional
bad-label probability is strictly below 2/5. The inequality also proves
that every such data outcome has positive probability. -/
theorem each (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card)
    (x : Fin N) :
    let f := (P:ℝ)*phase N (sourceMarked F).card
    0 < weight P U F x ∧ loss P U F f x / weight P U F x < 2/5 := by
  intro f
  obtain ⟨h₁,h₂⟩ := both V U F hP ht hp
  have h : loss P U F f x < 2/5*weight P U F x := by
    by_cases hx : x ∈ sourceMarked F
    · apply outcome U F _ x hx
      · intro i hi
        funext m
        simp only [profile U F ht hp, ite_eq_left hi, ite_eq_left hx]
      rwa [good_weight U F ht hp]
    · apply outcome U F _ x (mem_compl.mpr hx)
      · intro i hi
        funext m
        simp only [profile U F ht hp, ite_eq_right (mem_compl.mp hi), ite_eq_right hx]
      rwa [bad_weight (by omega) U F ht hp]
  have hn : 0 ≤ loss P U F f x := measureProb_nonneg _ _
  have hw : 0 < weight P U F x := by linarith
  exact ⟨hw, (div_lt_iff₀ hw).mpr h⟩

end Qatlib.Papers.QCounting98.MainResults.Conditional
