/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.HalfPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm of the derivative on the initial half of the path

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

/-- Uniform pointwise bound, allowing either sign. -/
def Bounded (f : Reg n → ℝ) := ∀ x, |f x| ≤ n+1

/-- The unperturbed interpolation meets the common bound. -/
theorem plain_box (n : ℕ) : Bounded (weightPot (n := n)) := by
  intro x
  rw [← Early.standard,cost,Equiv.refl_symm,Equiv.refl_apply,abs_of_nonneg (by positivity)]
  exact le_trans (by exact_mod_cast weight_le x : (weight x:ℝ) ≤ n) (by linarith)

/-- A single entry of minus one does not enlarge that bound. -/
theorem marked_box (n : ℕ) : Bounded (perturbedPot (n := n)) := by
  intro x
  by_cases hx : x = allOnes n
  · rw [hx,perturbedPot_allOnes,abs_neg,abs_one]
    simp
  rw [perturbedPot_of_ne hx]
  exact plain_box n x

/-- No dimension factor in the norm of a diagonal observable. -/
theorem diagonal_norm (hf : Bounded f) : ‖lift (diagonal f)‖ ≤ (n:ℝ)+1 := by
  have hh : (diagonal f).IsHermitian := by
    simp
  rw [← cfc_id ℝ _ (lift_self hh)]
  apply norm_cfc_le (by positivity)
  intro x hx
  rw [lift_spectrum] at hx
  have hm : x ∈ Set.range f := by
    simpa only [spectrum_diagonal] using hx
  obtain ⟨i,rfl⟩ := hm
  exact (Real.norm_eq_abs _).le.trans (hf i)

/-- The operator norm of the hopping kinetic term grows at most linearly. -/
theorem kinetic_norm (n : ℕ) : ‖lift (kinetic n)‖ ≤ (n:ℝ) := by
  have hh : (kinetic n).IsHermitian := by
    simpa [field] using field_hermitian (weightPot (n := n)) 0
  apply norm_bound hh (by positivity)
  intro v hv
  have h := kinetic_bound v
  rw [show v ⬝ᵥ v = 1 by simpa only [dotProduct,sq] using hv,mul_one] at h
  exact h

/-- The actual velocity bound includes the clock rescaling. -/
theorem rate_le (hf : Bounded f) : ‖rate f‖ ≤ (n:ℝ)+1 := by
  rw [rate,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h := (norm_sub_le _ _).trans (add_le_add (diagonal_norm hf) (kinetic_norm n))
  linarith

/-- The leakage numerator is quadratic even for a register of exponential dimension. -/
theorem budget [NeZero n] (h : Separated f) (hf : Bounded f) :
    Data.cost (data h).g ‖(data h).B‖ ≤ 2000000 * ((n:ℝ)+1)^2 := by
  change Data.cost (1/32) ‖rate f‖ ≤ _
  unfold Data.cost
  have h0 := norm_nonneg (rate f)
  have h1 := rate_le hf
  have h2 : ‖rate f‖^2 ≤ ((n:ℝ)+1)^2 := by gcongr
  norm_num
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
