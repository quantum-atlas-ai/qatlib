/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.TraceDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A commuting instance separates Equations (38) and (39)

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Foundations.PureStateMath.QubitPauli
variable {D m : ℕ} {δ : ℝ}


namespace ShortStep

/-- A negative identity Hamiltonian and one identity jump. -/
def opposite : Spec 2 1 :=
  ⟨-1,by simp [Matrix.IsHermitian],fun _ => 1⟩

/-- The rate is the identity, with no noncommutative correction. -/
theorem identity_rate : gram opposite.jump = 1 := by
  simp [opposite,gram]

/-- The energy and rate commute, and the printed equality holds. -/
theorem identity_effect (ht : 0 ≤ δ) : actual opposite δ = displayed opposite δ := by
  apply commuting opposite ht
  rw [identity_rate]
  exact Commute.one_left _

/-- Exact value of the left side of (39). -/
theorem identity_value (ht : 0 ≤ δ) : displayed opposite δ = δ^2 * (5/4) := by
  rw [displayed_scale opposite ht,identity_rate,show opposite.ham = -1 by rfl]
  have h : (1 : Operator 2) + (1/4 : ℂ) • (1 : Operator 2) =
      (5/4 : ℂ) • (1 : Operator 2) := by
    rw [show (5/4 : ℂ) = 1 + 1/4 by norm_num,add_smul,one_smul]
  rw [sq (-1 : Operator 2),neg_mul_neg,one_mul,one_pow,h,norm_smul,norm_one]
  norm_num

/-- The purported upper bound vanishes identically on this single qubit. -/
theorem identity_next (t : ℝ) : next opposite t = 0 := by
  rw [next,identity_rate,show opposite.ham = -1 by rfl]
  simp

/-- The intermediate inequality (39) fails independently of (38), at all positive times. -/
theorem equation39 (ht : 0 < δ) :
    actual opposite δ = displayed opposite δ ∧ next opposite δ < displayed opposite δ ∧
      actual opposite δ ≤ (δ * opposite.size)^2 := by
  refine ⟨identity_effect ht.le,?_,final_bound opposite ht.le⟩
  rw [identity_next,identity_value ht.le]
  positivity

/-- When the cross terms are retained, the usual triangle-inequality estimate
in (40) remains valid for every Hermitian energy and every jump family. -/
theorem equation40 (S : Spec D m) (t : ℝ) : next S t ≤ (t * S.size)^2 := by
  rw [next,sq (gram S.jump + S.ham),mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  have h : ‖gram S.jump + S.ham‖ ≤ S.size := by
    rw [S.size_eq,add_comm ‖S.ham‖]
    exact (norm_add_le _ _).trans (add_le_add_left S.gram_norm _)
  rw [sq S.size]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_self_le_mul_self (norm_nonneg _) h)

end ShortStep

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
