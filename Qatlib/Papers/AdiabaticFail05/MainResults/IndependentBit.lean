/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.TwoLevelPath
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The single bit in the structured example

Equations (11) and (12) of [FarhiGoldstoneGutmannNagaj2008] interpolate
between the minus-state projector and the bit-value projector. A real
orthonormal eigenbasis can be written using only square roots. The gap
is at least `1/√2` along the interpolation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.IndependentBit

open Matrix Qatlib.Foundations.PureStateMath
open scoped ContDiff Matrix.Norms.L2Operator

/-- Initial one-site term in Eq. (12). -/
def fieldBit : Matrix Bool Bool ℂ := (1/2 : ℂ) • (1 - PauliX)

/-- Energy zero for a zero bit and one for a one bit. -/
def costBit : Matrix Bool Bool ℂ := diagonal fun i => if i then 1 else 0

/-- The actual one-site interpolation in the reduced time variable. -/
def ham (s : ℝ) : Matrix Bool Bool ℂ :=
  ((1-s : ℝ) : ℂ) • fieldBit + (s : ℂ) • costBit

/-- Separation of the two energy levels. -/
def gap (s : ℝ) := Real.sqrt (s^2 + (1-s)^2)

/-- The gap stays uniformly positive, including at the avoided crossing. -/
theorem gap_bound (s : ℝ) : Real.sqrt (1/2) ≤ gap s := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (2*s-1)]

private theorem gap_pos (s : ℝ) : 0 < gap s :=
  (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2)).trans_le (gap_bound s)

private theorem gap_sq (s : ℝ) : gap s ^ 2 = s^2 + (1-s)^2 :=
  Real.sq_sqrt (by positivity)

/-- Length of the unnormalized lower eigenvector. -/
def scale (s : ℝ) := Real.sqrt ((gap s + s)^2 + (1-s)^2)

/-- Real zero-bit amplitude of the lower eigenvector. -/
def zeroAmplitude (s : ℝ) := (gap s + s) / scale s

/-- Real one-bit amplitude of the lower eigenvector. -/
def oneAmplitude (s : ℝ) := (1-s) / scale s

private theorem scale_pos {s : ℝ} (hs : 0 ≤ s) : 0 < scale s := by
  have h := gap_pos s
  unfold scale
  positivity

private theorem unit {s : ℝ} (hs : 0 ≤ s) : zeroAmplitude s ^ 2 + oneAmplitude s ^ 2 = 1 := by
  rw [zeroAmplitude, oneAmplitude, div_pow, div_pow, ← add_div]
  have h : scale s ^ 2 = (gap s + s)^2 + (1-s)^2 := Real.sq_sqrt (by positivity)
  rw [← h, div_self (pow_ne_zero _ (scale_pos hs).ne')]

private theorem relation₁ (s : ℝ) : (1-s) * oneAmplitude s = (gap s - s) * zeroAmplitude s := by
  unfold zeroAmplitude oneAmplitude
  rw [← mul_div_assoc, ← mul_div_assoc]
  congr 1
  nlinarith only [gap_sq s]

private theorem relation₂ (s : ℝ) : (1-s) * zeroAmplitude s = (gap s + s) * oneAmplitude s := by
  unfold zeroAmplitude oneAmplitude
  ring

/-- The instantaneous lower eigenstate, with positive zero-bit amplitude. -/
def lowerState (s : ℝ) : QState Bool := fun i => if i then oneAmplitude s else zeroAmplitude s

/-- The orthogonal real eigenstate obtained by a quarter-turn. -/
def upperState (s : ℝ) : QState Bool := fun i => if i then zeroAmplitude s else -(oneAmplitude s)

private theorem frames {s : ℝ} (hs : 0 ≤ s) :
    Normalized (lowerState s) ∧ Normalized (upperState s) ∧
      Qatlib.Foundations.PureStateMath.Inner (upperState s) (lowerState s) = 0 := by
  have h := unit hs
  simp [Normalized, lowerState, upperState, Complex.norm_real, Real.norm_eq_abs, sq_abs, inner_apply,
    h, (add_comm _ _).trans h]
  ring

private theorem gap_smooth (s : ℝ) : ContDiffAt ℝ 2 gap s := by
  unfold gap
  apply ContDiffAt.sqrt (by fun_prop)
  have h : 0 < s^2 + (1-s)^2 := (gap_sq s) ▸ pow_pos (gap_pos s) 2
  exact h.ne'

private theorem frame_smooth {s : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 lowerState s ∧ ContDiffAt ℝ 2 upperState s := by
  have hg := gap_smooth s
  have hd : ContDiffAt ℝ 2 scale s := by
    unfold scale
    refine ContDiffAt.sqrt ?_ ?_
    · exact ((hg.add contDiffAt_id).pow 2).add
        ((contDiffAt_const.sub contDiffAt_id).pow 2)
    · have := gap_pos s
      positivity
  have ha : ContDiffAt ℝ 2 (fun t => (zeroAmplitude t:ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s
      ((hg.add contDiffAt_id).div hd (scale_pos hs).ne')
  have hb : ContDiffAt ℝ 2 (fun t => (oneAmplitude t:ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s
      ((contDiffAt_const.sub contDiffAt_id).div hd (scale_pos hs).ne')
  constructor
  · apply contDiffAt_pi.mpr
    rintro (_|_)
    · exact ha
    · exact hb
  · apply contDiffAt_pi.mpr
    rintro (_|_)
    · simpa [upperState] using hb.neg
    · exact ha

/-- The initial-site term is an orthogonal projection. -/
theorem field_projection : fieldBit.IsHermitian ∧ fieldBit * fieldBit = fieldBit := by
  constructor
  · rw [IsHermitian]
    ext i j
    cases i <;> cases j <;> norm_num [fieldBit, PauliX, permMatrix]
  · ext i j
    cases i <;> cases j <;>
      norm_num [fieldBit, PauliX, permMatrix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]

/-- The interpolation is self-adjoint at every reduced time. -/
theorem ham_hermitian (s : ℝ) : (ham s).IsHermitian := by
  have hc : costBit.IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i => by cases i <;> simp [IsSelfAdjoint]
  exact (field_projection.1.smul (by simp [IsSelfAdjoint, RCLike.star_def])).add
    (hc.smul (by simp [IsSelfAdjoint, RCLike.star_def]))

/-- The interpolating single-site Hamiltonian is continuous. -/
theorem ham_continuous : Continuous ham := by
  unfold ham
  fun_prop

private theorem eigen (s : ℝ) :
    ham s *ᵥ lowerState s = (((1-gap s)/2:ℝ):ℂ) • lowerState s ∧
    ham s *ᵥ upperState s = (((1+gap s)/2:ℝ):ℂ) • upperState s := by
  have h₁ : ((1:ℂ)-s) * oneAmplitude s = ((gap s:ℂ)-s)*zeroAmplitude s := by
    exact_mod_cast relation₁ s
  have h₂ : ((1:ℂ)-s) * zeroAmplitude s = ((gap s:ℂ)+s)*oneAmplitude s := by
    exact_mod_cast relation₂ s
  constructor <;> funext i <;> cases i <;>
    simp [ham, fieldBit, costBit, Matrix.mulVec, dotProduct, PauliX, permMatrix, lowerState,
      upperState, Matrix.one_apply]
  · linear_combination -h₁/2
  · linear_combination -h₂/2
  · linear_combination -h₂/2
  · linear_combination h₁/2

/-- The explicit eigenframe meets every hypothesis of Appendix A. -/
def path : TwoLevelPath where
  ham := ham
  low := fun s => (1 - gap s) / 2
  high := fun s => (1 + gap s) / 2
  ground := lowerState
  excited := upperState
  hermitian := fun s _ => ham_hermitian s
  positive := fun s _ => by linarith [gap_pos s]
  ground_norm := fun _ hs => by exact (frames hs.1).1
  excited_norm := fun _ hs => by exact (frames hs.1).2.1
  orthogonal := fun _ hs => by exact (frames hs.1).2.2
  ground_eigen := fun s _ => by exact (eigen s).1
  excited_eigen := fun s _ => by exact (eigen s).2
  ground_smooth := fun _ hs => by exact (frame_smooth hs.1).1.of_le (by norm_num)
  excited_smooth := fun _ hs => by exact (frame_smooth hs.1).2
  gap_smooth := fun s _ => by
    rw [show (fun t => (1+gap t)/2 - (1-gap t)/2) = gap from funext fun t => by ring]
    exact (gap_smooth s).of_le (by norm_num)

/-- The prescribed initial state is the plus state. -/
theorem initial : path.ground 0 = Plus := by
  funext i
  cases i <;> simp [path, Plus, hadamard_apply_false, lowerState, oneAmplitude,
    zeroAmplitude, scale, gap, one_div] <;> norm_num

/-- At the end the two eigenstates are the bit-value basis. -/
theorem terminal :
    path.ground 1 = Qatlib.Foundations.PureStateMath.Ket false ∧
    path.excited 1 = Qatlib.Foundations.PureStateMath.Ket true := by
  have hs : scale 1 = 2 := by
    simp [scale, gap, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1+1)]
    norm_num
  constructor <;> funext i <;> cases i <;>
    norm_num [path, lowerState, upperState, zeroAmplitude, oneAmplitude, hs, gap,
      Qatlib.Foundations.PureStateMath.Ket]

end Qatlib.Papers.AdiabaticFail05.MainResults.IndependentBit
