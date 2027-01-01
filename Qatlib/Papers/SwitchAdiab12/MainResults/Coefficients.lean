/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.BlockSolver
public import Qatlib.Papers.SwitchAdiab12.MainResults.ProjectionSmooth
public import Qatlib.Papers.SwitchAdiab12.MainResults.ConvolutionAlgebra

@[expose] public section

/-!
# Constructing each coefficient from the spectral branch

The recursion uses the complementary inverse at the isolated level.
Its input is the Hamiltonian path and spectral data alone. The two
equations that characterize (II.3) in [ElgartHagedorn2012SwitchAdiab]
are proved separately from the recursion.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Hierarchy Finset

/-- The Nenciu coefficients, starting at the full spectral projection. Each next
order uses only earlier coefficients and the derivative of the previous order. -/
def B : ℕ → ℝ → (E →L[ℂ] E)
  | 0 => A.P
  | n + 1 => fun s => correction (A.P s) (A.R s)
      (∑ i : Fin n, B (i.val + 1) s * B (n - i.val) s)
      (Complex.I • deriv (B n) s)
termination_by n => n
decreasing_by all_goals omega

/-- The leading coefficient coincides with the instantaneous spectral projection. -/
@[simp] theorem B_zero : A.B 0 = A.P := by rw [B]

/-- At every positive order the lower-order sum has the exact limits in (II.4).
The commutator source is i times the preceding derivative. -/
theorem B_succ (n : ℕ) (s : ℝ) :
    A.B (n + 1) s = correction (A.P s) (A.R s)
      (interiorSum (fun j => A.B j s) n) (Complex.I • deriv (A.B n) s) := by
  rw [B]
  exact congrArg (fun S => correction (A.P s) (A.R s) S (Complex.I • deriv (A.B n) s))
    (Fin.sum_univ_eq_sum_range (fun i => A.B (i + 1) s * A.B (n - i) s) n)

/-- Every coefficient of the expansion is smooth in the operator norm. -/
theorem smooth_B (n : ℕ) : ContDiff ℝ ∞ (A.B n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [B_zero]; exact A.smooth_P
    | succ n =>
      have hs : ContDiff ℝ ∞ (fun s => interiorSum (fun j => A.B j s) n) := by
        apply ContDiff.sum
        intro i hi
        have hl := mem_range.mp hi
        exact (ih (i + 1) (by omega)).mul (ih (n - i) (by omega))
      have hv : ContDiff ℝ ∞ (fun s => Complex.I • deriv (A.B n) s) :=
        ContDiff.const_smul Complex.I (contDiff_infty_iff_deriv.mp (ih n (by omega))).2
      have hp := A.smooth_P
      have hr := A.smooth_R
      rw [show A.B (n + 1) = _ from funext (A.B_succ n)]
      exact (((contDiff_const (c := (1 : E →L[ℂ] E))).sub (hp.add hp)).mul hs).add
        (((hr.mul hv).mul hp).sub ((hp.mul hv).mul hr))

/-- The first correction is obtained by applying the inverse commutator to
i times the projection derivative, with no diagonal term. -/
theorem first (s : ℝ) :
    A.B 1 s = Complex.I •
      (A.R s * deriv A.P s * A.P s - A.P s * deriv A.P s * A.R s) := by
  rw [A.B_succ 0, B_zero, correction]
  simp only [interiorSum, range_zero, sum_empty, mul_zero, zero_add,
    mul_smul_comm, smul_mul_assoc, smul_sub]

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
