/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetNorm
public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering exactly the diagonal blocks by averaging phase gates

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {D E : ℕ}


namespace ResetExample

/-- The block-diagonal part of a joint matrix, with the system listed first. -/
def mainPart (H : Joint D E) : Joint D E :=
  Matrix.of fun i j => if i.2 = j.2 then H i j else 0

/-- A diagonal unitary that phases every sector by a Fourier character. -/
def kick (D : ℕ) (k : Fin E) : Joint D E :=
  Matrix.diagonal fun i => primRoot E ^ ((i.2.val:ℤ) * (k.val:ℤ))

theorem kick_unitary (D : ℕ) (k : Fin E) :
    kick D k ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,kick,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply, RCLike.star_def, ←Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,norm_primRoot_zpow,one_pow,Complex.ofReal_one]

/-- Conjugation by the zero-frequency kick. -/
theorem kick_zero [NeZero E] (D : ℕ) : kick D (0:Fin E) = 1 := by
  rw [kick,←Matrix.diagonal_one]
  congr 1

/-- Matrix entries of a single conjugation. -/
theorem phase_entry (H : Joint D E) (k : Fin E) (i j : Fin D × Fin E) :
    ((kick D k)ᴴ * H * kick D k) i j =
      primRoot E ^ (((j.2.val:ℤ) - i.2.val) * (k.val:ℤ)) * H i j := by
  rw [kick,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Pi.star_apply, RCLike.star_def,primRoot_conj_zpow]
  rw [sub_mul,sub_eq_neg_add,zpow_add₀ (primRoot_ne_zero E)]
  ring

/-- An exact finite sum with no support assumption on the blocks. -/
theorem twirl [NeZero E] (H : Joint D E) :
    ∑ k : Fin E, (kick D k)ᴴ * H * kick D k = (E:ℂ) • mainPart H := by
  ext i j
  simp only [Matrix.sum_apply,phase_entry,←Finset.sum_mul,Matrix.smul_apply,smul_eq_mul,
    mainPart,Matrix.of_apply]
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h,h,sub_self,sum_primRoot_zpow_of_dvd (NeZero.pos E) (Int.dvd_zero _)]
  · have hd : ¬ (E:ℤ) ∣ ((j.2.val:ℤ) - i.2.val) := by
      intro hd
      have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      exact h (Fin.ext (by omega))
    rw [ite_eq_right h,sum_primRoot_zpow (NeZero.pos E) hd,zero_mul,mul_zero]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
