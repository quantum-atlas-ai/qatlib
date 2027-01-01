/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.LateBit
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Meet
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation of the aligned states through the second half

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

open IndependentRegister

/-- A constant phase rotation preserves the reference differential equation. -/
theorem rotate (n : ℕ) (T : ℝ) (z : ℂ) :
    Evolves (fun t => Hamming.path weightPot (t/T))
      (fun t => z • run n T t) T := by
  have h := (equation (weightPot (n := n)) T).1
  rw [reference] at h
  refine ⟨h.continuous.const_smul z,fun t ht => ?_⟩
  rw [mulVec_smul,smul_comm]
  exact (h.equation t ht).const_smul z

/-- Quantitative comparison after the midpoint, charged only at the single
coordinate where the two cost functions differ. -/
theorem second_half [NeZero n] (hn : 100 ≤ n) (ht : 0 < T)
    (hl : ∀ t ∈ Icc (T/2) T, ‖run n T t (allOnes n)‖ ≤ (1/2:ℝ)^n) :
    Real.sqrt (success (perturbedPot (n := n)) T) ≤
      4 * Tracking.tolerance n T + (1+T*((n:ℝ)+1))*(1/2:ℝ)^n := by
  obtain ⟨z,hz,hm⟩ := Tracking.matched hn ht
  let v := fun t => z • run n T t
  have hc (t : ℝ) (hs : t ∈ Icc (T/2) T) : ‖v t (allOnes n)‖ ≤ (1/2:ℝ)^n := by
    simp only [v,Pi.smul_apply,smul_eq_mul,norm_mul,hz,one_mul]
    exact hl _ hs
  have hd : ∀ t ∈ Ioo (T/2) T, Real.sqrt (nrmSq
      ((Hamming.path perturbedPot (t/T) - Hamming.path weightPot (t/T)) *ᵥ v t)) ≤
      ((n:ℝ)+1)*(1/2:ℝ)^n := by
    intro t hs
    have hi : t/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs.1]) ht.le,(div_le_one ht).mpr hs.2.le⟩
    rw [corner_action hi]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) hi.2)
      (hc t (Ioo_subset_Icc_self hs)) (norm_nonneg _) (by positivity)
  have hh := compare (equation (perturbedPot (n := n)) T).1 (rotate n T z)
    (show 0 ≤ T/2 by positivity) le_rfl (show T/2 ≤ T by linarith)
    (fun _ _ => Crossing.hermitian _ _) (fun _ _ => Crossing.hermitian _ _) (by positivity) hd
  rw [corner_readout]
  refine (pointwise _ _ (v T)).trans ?_
  have h1 := hc T (right_mem_Icc.mpr (by linarith))
  have h2 := hh.trans (add_le_add_left hm _)
  have h3 := mul_le_mul_of_nonneg_right (show T-T/2 ≤ T by linarith)
    (show 0 ≤ ((n:ℝ)+1)*(1/2:ℝ)^n by positivity)
  unfold v at *
  linarith only [h1,h2,h3]

/-- A single dimension-independent threshold suffices for the late estimate. -/
theorem after :
    ∃ B : ℝ, 0 < B ∧ ∀ T ≥ B, ∀ n : ℕ, 100 ≤ n →
      Real.sqrt (success (perturbedPot (n := n)) T) ≤
        4 * Tracking.tolerance n T + (1+T*((n:ℝ)+1))*(1/2:ℝ)^n := by
  obtain ⟨B,hb,h⟩ := late_corner
  refine ⟨B,hb,?_⟩
  intro T ht n hn
  let _ : NeZero n := ⟨by omega⟩
  exact second_half hn (hb.trans_le ht) (h T ht n)

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
