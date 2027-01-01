/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Moments

/-!
# Recovering both matrices from a linear number of time samples

The main-text trial family in arXiv:1901.07653v3, p. 5, consists of
the even steps through 2m. The two real arrays indexed by 0 through
2m determine every entry of the two (m+1) by (m+1) matrices. A sample
at odd time can be needed at the midpoint of two retained columns.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.EvenTable

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι}
open Trajectory Pencil

variable {m : ℕ}

/-- The physical time label of a retained column. -/
def evenTime (i : Fin (m+1)) : Fin (2*m+1) := ⟨2*i.val,by omega⟩

/-- Midpoint label in the entire original trajectory. -/
def midpoint (i j : Fin (m+1)) : Fin (2*m+1) := ⟨i.val+j.val,by omega⟩

/-- The average of the even physical times is this integer midpoint. -/
theorem midpoint_eq (i j : Fin (m+1)) :
    (evenTime i).val + (evenTime j).val = 2*(midpoint i j).val := by
  simp only [evenTime,midpoint]
  omega

/-- There are exactly 2m+1 midpoint slots, and every slot is used.
Numerical values in those slots need not be different. -/
theorem all_midpoints (r : Fin (2*m+1)) :
    ∃ i j : Fin (m+1), midpoint i j = r := by
  by_cases h : r.val ≤ m
  · exact ⟨⟨r.val,by omega⟩,0,Fin.ext (by simp [midpoint])⟩
  · exact ⟨Fin.last m,⟨r.val-m,by omega⟩,Fin.ext (by simp [midpoint]; omega)⟩

/-- Normalized QLanczos columns, including the column at time zero. -/
def columns (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (m : ℕ) (i : Fin (m+1)) : State ι :=
  column H τ ψ (evenTime i).val

/-- Unnormalized columns, with the same retained labels. -/
def rawColumns (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (m : ℕ) (i : Fin (m+1)) : State ι :=
  raw H τ ψ (evenTime i).val

/-- The input array of real normalization factors n_l. -/
def factors (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (m : ℕ) (l : Fin (2*m+1)) : ℝ :=
  factor H τ ψ l.val

/-- The real energy of each state in the full normalized trajectory. -/
def energies (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (m : ℕ) (l : Fin (2*m+1)) : ℝ :=
  (hamCLM H).rayleighQuotient (column H τ ψ l.val)

/-- Form S from only the normalization array. -/
def overlapTable (a : Fin (2*m+1) → ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of fun i j => ((a (evenTime i) * a (evenTime j) / a (midpoint i j)^2 : ℝ) : ℂ)

/-- Form the second matrix from S and the real energy array. -/
def hamiltonianTable (a b : Fin (2*m+1) → ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of fun i j => overlapTable a i j * (b (midpoint i j) : ℂ)

/-- For a normalized trajectory an energy sample is the usual expectation
of H at that time. -/
theorem energy_sample (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) (r : Fin (2*m+1)) :
    (energies H τ ψ m r : ℂ) = ⟪column H τ ψ r.val, hamCLM H (column H τ ψ r.val)⟫_ℂ := by
  rw [energies,ContinuousLinearMap.rayleighQuotient,unit_column H τ hψ,one_pow,div_one]
  exact ((ham_symmetric hH).coe_reApplyInnerSelf_apply _).trans (ham_symmetric hH _ _)

/-- The table formulas recover both exact physical matrices. -/
theorem recover (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) (m : ℕ) :
    overlapTable (factors H τ ψ m) = gram ℂ (columns H τ ψ m) ∧
    hamiltonianTable (factors H τ ψ m) (energies H τ ψ m) =
      energyMatrix H (columns H τ ψ m) := by
  have hs : overlapTable (factors H τ ψ m) = gram ℂ (columns H τ ψ m) := by
    ext i j
    exact (Moments.overlap hH τ ψ (midpoint_eq i j)).symm
  refine ⟨hs,?_⟩
  ext i j
  rw [hamiltonianTable,of_apply,hs,energy_sample hH τ hψ]
  exact (Moments.energy hH τ hψ (midpoint_eq i j)).symm

/-- Normalizing the retained columns does not change the trial subspace. -/
theorem same_space (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (m : ℕ) :
    trialSpace (columns H τ ψ m) = trialSpace (rawColumns H τ ψ m) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · rw [columns,column_eq]
    exact (trialSpace (rawColumns H τ ψ m)).smul_mem _ (mem_trial _ i)
  · let S := trialSpace (columns H τ ψ m)
    have hh := mem_trial (columns H τ ψ m) i
    rw [columns,column_eq] at hh
    have hn : (factor H τ ψ (evenTime i).val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (factor_pos H τ hψ _).ne'
    have hr := S.smul_mem (factor H τ ψ (evenTime i).val : ℂ)⁻¹ hh
    rw [inv_smul_smul₀ hn] at hr
    exact hr

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.EvenTable
