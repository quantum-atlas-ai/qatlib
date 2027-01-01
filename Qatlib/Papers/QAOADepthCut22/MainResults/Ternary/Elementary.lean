/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Series

@[expose] public section

/-!
# Elementary functions evaluated by the interval verifier

The same Horner polynomial is used on a real argument and on a pure
imaginary argument. The latter produces both trigonometric values.
The guard is a comparison of natural numbers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Ball

/-- A sufficient, directly checkable bound for the common exponential remainder. -/
def small (x : Ball) := x.p + x.n + x.r ≤ 4*unit

instance (x : Ball) : Decidable x.small := inferInstanceAs (Decidable (x.p + x.n + x.r ≤ 4*unit))

/-- Interval recurrence for a real exponential. -/
def realSeries (x : Ball) : ℕ → ℕ → Ball
  | 0,_ => 1
  | n+1,j => 1 + (realSeries x n (j+1)*x).divide (j+1)

/-- Interval recurrence for an exponential on the imaginary axis. -/
def circularSeries (x : Ball) : ℕ → ℕ → Ball × Ball
  | 0,_ => (1,0)
  | n+1,j =>
    let f := circularSeries x n (j+1)
    (1 - (x*f.2).divide (j+1), (x*f.1).divide (j+1))

/-- Enclose the real exponential. -/
def exponential (x : Ball) := (x.realSeries 79 0).widen.trim

/-- Enclose the cosine and the sine, in this order. -/
def circular (x : Ball) :=
  let f := x.circularSeries 79 0
  (f.1.widen.trim,f.2.widen.trim)

variable {x : Ball} {a : ℝ}

theorem Holds.small (hx : x.Holds a) (h : x.small) : |a| ≤ 4 := by
  have hc : (x.p:ℝ) + x.n + x.r ≤ 4*(unit:ℝ) := by
    unfold Ball.small at h
    exact_mod_cast h
  have hd := hx.scaled.trans hc
  rw [abs_mul,abs_of_pos unit_real_pos,mul_comm 4] at hd
  exact le_of_mul_le_mul_left hd unit_real_pos

private theorem real_series (hx : x.Holds a) (n j : ℕ) :
    (x.realSeries n j).Holds (horner a n j).re := by
  induction n generalizing j with
  | zero => simpa [realSeries,horner] using holds_one
  | succ n ih =>
    rw [realSeries,horner]
    simp only [Complex.add_re,Complex.one_re,Complex.div_natCast_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [mul_comm a]
    exact holds_one.add (((ih (j+1)).mul hx).divide (Nat.succ_pos j))

private theorem circular_series (hx : x.Holds a) (n j : ℕ) :
    let z := horner ((a:ℂ)*Complex.I) n j
    (x.circularSeries n j).1.Holds z.re ∧ (x.circularSeries n j).2.Holds z.im := by
  induction n generalizing j with
  | zero => simpa [circularSeries,horner] using And.intro holds_one holds_zero
  | succ n ih =>
    dsimp only
    rw [circularSeries,horner]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,mul_one,add_zero,zero_add,zero_sub,neg_div,
      ← sub_eq_add_neg]
    exact ⟨holds_one.sub ((hx.mul (ih (j+1)).2).divide (Nat.succ_pos j)),
      (hx.mul (ih (j+1)).1).divide (Nat.succ_pos j)⟩

/-- The integer exponential routine encloses the exact real value. -/
theorem Holds.exponential (hx : x.Holds a) (h : x.small) :
    x.exponential.Holds (Real.exp a) := by
  refine ((real_series hx 79 0).widen ?_).trim
  have hz : ‖(a:ℂ)‖ ≤ 4 := by simpa using hx.small h
  have he := (Complex.abs_re_le_norm _).trans (tail_bound hz)
  rw [Complex.sub_re,← Complex.ofReal_exp,Complex.ofReal_re] at he
  exact he

/-- The pair of integer routines encloses both trigonometric components. -/
theorem Holds.circular (hx : x.Holds a) (h : x.small) :
    x.circular.1.Holds (Real.cos a) ∧ x.circular.2.Holds (Real.sin a) := by
  have hz : ‖(a:ℂ)*Complex.I‖ ≤ 4 := by simpa using hx.small h
  have hb := tail_bound hz
  have he := (Complex.abs_re_le_norm _).trans hb
  have hf := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_re,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  rw [Complex.sub_im,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at hf
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,
    Complex.add_im,Complex.mul_im,zero_add] at he hf
  have ht := circular_series hx 79 0
  exact ⟨(ht.1.widen he).trim,(ht.2.widen hf).trim⟩

end Ball

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
