/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Network

@[expose] public section

/-!
# Nonnegative amplitudes and the decoded low-weight control vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

theorem before_real (j₀ : J) (w : A) (a : J × A) :
    (‖before R j₀ w a‖:ℂ) = before R j₀ w a := by
  rw [before,nonnegativePrepare_column _ _ R.mu_nonneg]
  split
  next hp =>
    rw [coefficientPrepare,nonnegativePrepare_column _ _ (fun _ => Real.sqrt_nonneg _),
      norm_mul,Complex.norm_of_nonneg (R.mu_nonneg _),
      Complex.norm_of_nonneg (Real.sqrt_nonneg _),Complex.ofReal_mul]
  next hp =>
    have he := le_antisymm (le_of_not_gt hp) (R.mass_nonneg a.1)
    simp [Rows.mu,he]

theorem product_real (a : Fin r → J × A) :
    (‖beforeWord R z.1 z.2 a‖:ℂ) = beforeWord R z.1 z.2 a := by
  rw [beforeWord,norm_prod,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => before_real _ _ _ _

theorem product_normalized (hp : 0 < R.weight) (r : ℕ) :
    (∑ a : Fin r → J × A, ‖beforeWord R z.1 z.2 a‖^2) = 1 := by
  have he := Fintype.prod_sum (fun _ : Fin r => fun a => ‖before R z.1 z.2 a‖^2)
  simpa only [beforeWord,norm_prod,Finset.prod_pow,before_normalized R z.1 z.2 hp,
    Finset.prod_const_one] using he.symm

/-- Amplitude on a pair of compressed control registers. The second
register already contains the entire joint word. -/
def loaded (r h : ℕ) :=
  before (compressed R z r h) (vacant z.1 r h) (vacant z r h)

/-- The compressed column, read back on the full alphabet, with
zero amplitudes above the cutoff. -/
def decoded (h : ℕ) (a : Fin r → J × A) :=
  if ha : count z a ≤ h then loaded R z r h (address ⟨a,ha⟩,⟨a,ha⟩) else 0

theorem decoded_real (h : ℕ) (a : Fin r → J × A) :
    (‖decoded R z h a‖:ℂ) = decoded R z h a := by
  unfold decoded
  split
  · exact before_real _ _ _ _
  · simp

theorem off_address (j : Small z.1 r h) (a : Small z r h) (hj : j ≠ address a) :
    loaded R z r h (j,a) = 0 := by
  have hx : labels a.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
  have he : (compressed R z r h).coeff j a = 0 := ite_eq_right hx
  have hn : ‖loaded R z r h (j,a)‖^2 = 0 := by
    rw [loaded,before_law,law]
    simp only [he,norm_zero,mul_zero,zero_div]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
