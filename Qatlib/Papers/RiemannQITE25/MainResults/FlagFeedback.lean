/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction

@[expose] public section

/-!
# A local correction cannot erase both outcomes of a logical AND

After the phase has been applied to a computed flag, a Hadamard
measurement has two outcomes of equal probability. The intended phase
is part of the data state. Here the AND computation may also have
introduced arbitrary address-dependent phases. Even so, at least one
outcome requires a joint correction on the controls if each isolated
flag is to be erased exactly on every input. For the phase-free AND,
it is precisely the negative outcome that requires a joint operation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagFeedback

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

/-- Multiplication of the data amplitudes by the measured column, including
the extra phase of the AND gate, before the classical correction. -/
def factor (b : Bool) (d : Pair → ℂ) (x : Pair) : ℂ :=
  measureReset b false (x.1 && x.2) * d x

/-- The two measurement branches are unbiased even if the two controls
are entangled with an arbitrary finite reference system. -/
theorem half {ι : Type} [Fintype ι] (b : Bool) {d : Pair → ℂ} (hd : ∀ x, ‖d x‖ = 1)
    {ψ : QState (Pair × ι)} (hψ : Normalized ψ) :
    ∑ x : Pair × ι, ‖factor b d x.1 * ψ x‖ ^ 2 = 1 / 2 := by
  have hf (x : Pair) : ‖factor b d x‖ ^ 2 = 1 / 2 := by
    simp only [factor, measureReset, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
      Hadamard, norm_mul, hd, mul_one]
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  simp only [norm_mul, mul_pow, hf, ← Finset.mul_sum]
  exact (congrArg ((1 / 2 : ℝ) * ·) hψ).trans (mul_one _)

/-- A branch is restored on all data inputs, retaining its single overall
amplitude and no residual address dependence. -/
def Restores (b : Bool) (d : Pair → ℂ) (M : Matrix Pair Pair ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ M * Matrix.diagonal (factor b d) = z • (1 : Matrix Pair Pair ℂ)

/-- A product correction, allowing arbitrary linear maps on each input wire. -/
def Separate (M : Matrix Pair Pair ℂ) : Prop :=
  ∃ A B : Matrix Bool Bool ℂ, M = TensorGate A B

/-- A product correction forces the determinant of the input phase
array to vanish. This uses the four diagonal entries of the map. -/
theorem cross {b : Bool} {d : Pair → ℂ} {M : Matrix Pair Pair ℂ}
    (hr : Restores b d M) (hs : Separate M) :
    factor b d (false,false) * factor b d (true,true) =
      factor b d (false,true) * factor b d (true,false) := by
  obtain ⟨z,hz,h⟩ := hr
  obtain ⟨A,B,rfl⟩ := hs
  have he (i j : Bool) : A i i * B j j * factor b d (i,j) = z := by
    have hv := congrArg (fun U : Matrix Pair Pair ℂ => U (i,j) (i,j)) h
    simpa only [Matrix.mul_diagonal, tensorGate_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] using hv
  apply mul_left_cancel₀ (mul_ne_zero hz hz)
  calc
    _ = (A false false * B true true * factor b d (false,true)) *
        (A true true * B false false * factor b d (true,false)) *
        (factor b d (false,false) * factor b d (true,true)) := by rw [he,he]
    _ = (A false false * B false false * factor b d (false,false)) *
        (A true true * B true true * factor b d (true,true)) *
        (factor b d (false,true) * factor b d (true,false)) := by ring
    _ = _ := by rw [he,he]

/-- The two opposite signs at `11` make simultaneous local correction
impossible even with address-dependent phases from the forward computation. -/
theorem joint_required {d : Pair → ℂ} (hd : ∀ x, d x ≠ 0)
    {M : Bool → Matrix Pair Pair ℂ} (hr : ∀ b, Restores b d (M b)) :
    ¬ (Separate (M false) ∧ Separate (M true)) := by
  rintro ⟨h₀,h₁⟩
  have h := cross (hr false) h₀
  have h' := cross (hr true) h₁
  have hf (x : Pair) : factor false d x ≠ 0 := by
    simpa [factor, measureReset, Hadamard] using
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (show Real.sqrt 2 ≠ 0 by positivity))) (hd x)
  have hw := mul_ne_zero (hf (false,false)) (hf (true,true))
  apply hw
  simp only [factor, measureReset, Matrix.of_apply, Hadamard, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] at h h' ⊢
  linear_combination h / 2 - h' / 2

/-- For an AND with no extra phase, omitting the correction after
the negative result cannot be repaired by single-qubit gates. -/
theorem negative {M : Matrix Pair Pair ℂ} (h : Restores true (fun _ => 1) M) :
    ¬ Separate M := by
  have he : Restores false (fun _ => 1) 1 := by
    refine ⟨(Real.sqrt 2 : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)), ?_⟩
    ext i j
    simp [factor, measureReset, Hadamard, Matrix.one_apply]
  let W (b : Bool) := if b then M else 1
  have hw : ∀ b, Restores b (fun _ => 1) (W b) := by
    rintro (_|_) <;> first | exact he | exact h
  exact fun hs => joint_required (fun _ => one_ne_zero) hw
    ⟨⟨1,1,tensorGate_one.symm⟩,hs⟩

end Qatlib.Papers.RiemannQITE25.MainResults.FlagFeedback
