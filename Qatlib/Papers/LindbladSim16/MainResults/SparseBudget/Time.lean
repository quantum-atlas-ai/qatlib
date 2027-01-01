/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Schedule
public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Bound

@[expose] public section

/-!
# A reference-independent time scale for all admissible sparse lists
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

/-- Allow a polynomial overhead on Eq. (12) so that the scalar
weights and the entire plan can be fixed before querying the device. -/
def inflation (d n m : ℕ) := 1+(4*d^2*(2*n+1)+m*(4*d^2*(2*n+1))^2)

theorem inflation_eq (d n m : ℕ) : (inflation d n m:ℝ) = 1+factor d n m := by
  simp only [inflation,factor,overhead]
  push_cast
  rfl

theorem inflation_one (d n m : ℕ) : 1 ≤ (inflation d n m:ℝ) := by
  rw [inflation_eq]
  exact le_add_of_nonneg_right (SparseData.factor_nonneg _ _ _)

theorem inflation_mono (hd : d ≤ r) (hn : n ≤ r) (hm : m ≤ r) :
    inflation d n m ≤ inflation r r r := by unfold inflation; gcongr

/-- The product is at least one and dominates tS. -/
def horizon (d n m : ℕ) (τ : ℝ) := (inflation d n m:ℝ)*scale τ

theorem horizon_ge (d n m : ℕ) (τ : ℝ) : scale τ ≤ horizon d n m τ :=
  le_mul_of_one_le_left (Ordinary.time_pos τ).le (inflation_one d n m)

theorem horizon_one (d n m : ℕ) (τ : ℝ) : 1 ≤ horizon d n m τ :=
  (Ordinary.time_ge τ).trans (horizon_ge d n m τ)

theorem horizon_scale (d n m : ℕ) (τ : ℝ) : scale (horizon d n m τ) = horizon d n m τ :=
  max_eq_right (horizon_one _ _ _ _)

theorem step_bound (v : Fin D ≃ Reg n) (m d l : ℕ) (hS : 0 < S) (ht : 0 ≤ t) :
    (steps v m d l hS t:ℝ) ≤ 4*horizon d n m (t*S) := by
  let L := lists v l hS (blank D m d hS)
  have hL : L.scale ≤ factor d n m*S := SparseData.list_bound v l hS _
  have hl : t*L.scale ≤ horizon d n m (t*S) := by
    refine (mul_le_mul_of_nonneg_left hL ht).trans ?_
    rw [mul_left_comm,horizon,inflation_eq]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_max_right _ _)
      (mul_nonneg ht hS.le) (add_nonneg zero_le_one (SparseData.factor_nonneg _ _ _))
  exact (Ordinary.short L.scale t).trans
    (mul_le_mul_of_nonneg_left (max_le (horizon_one _ _ _ _) hl) (by norm_num))

/-- Tighten the target fed to the physical sampler so its mesh
allowance is a known function of the aggregate bound. -/
theorem adjust (hs : 0 < s) (hτ : 1 ≤ τ) (hb : (s:ℝ) ≤ 4*τ) (he : 0 < ε) :
    let a := budget τ ε
    0 < s*a ∧ s*a ≤ ε ∧ allowance s (s*a) = a := by
  intro a
  have hk : 0 < (s:ℝ) := by exact_mod_cast hs
  have ha : 0 < a := (Ordinary.budget_bounds _ he).1
  have hp := (Ordinary.budget_bounds τ he).2
  rw [scale,max_eq_right hτ] at hp
  have hh : s*a ≤ 4*accuracy ε := by
    refine (mul_le_mul hb hp ha.le (by linarith only [hτ])).trans_eq ?_
    rw [mul_assoc,mul_div_cancel₀ _ (zero_lt_one.trans_le hτ).ne']
  rw [accuracy] at hh
  have hu : s*a ≤ 1 := by linarith only [hh,min_le_right ε (2:ℝ)]
  refine ⟨mul_pos hk ha,by linarith only [hh,min_le_left ε (2:ℝ),he],?_⟩
  rw [allowance,min_eq_left hu,mul_div_cancel_left₀ _ hk.ne']

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
