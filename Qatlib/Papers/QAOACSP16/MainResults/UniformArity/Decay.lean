/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantifying the distinction between fixed and uniformly varying arity

For any proposed exponential coefficient and any lower arity threshold,
a larger arity makes the two exponential moments smaller even after
multiplication by three times the square of the auxiliary table size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open Holes

/-- A simple lower bound on the auxiliary table size. -/
theorem quadratic {h : ℕ} (hh : 4 ≤ h) : (h:ℝ)^2 ≤ size h := by
  induction h,hh using Nat.le_induction with
  | base => norm_num [size]
  | succ h hh ih =>
    have hu : (4:ℝ) ≤ h := by exact_mod_cast hh
    rw [size,pow_succ (2:ℝ) h,Nat.cast_succ]
    unfold size at ih
    nlinarith only [ih,hu,sq_nonneg ((h:ℝ)-2)]

/-- A matching crude upper estimate convenient on the logarithmic scale. -/
theorem size_le (h : ℕ) : size h ≤ Real.exp h := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa only [size,← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he h

/-- The coefficient decays faster than an arbitrary prescribed
single exponential even after polynomial losses in the table size. -/
theorem fast {C : ℝ} (hc : 0 < C) (N : ℕ) :
    ∃ h : ℕ, N ≤ h ∧ 4 ≤ h ∧
      size h ^ 2 * (3*Real.exp (-size h/1024)) < Real.exp (-C*(h+1:ℝ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1024*(2*C+4))
  let h := n+N+4
  have hh : 4 ≤ h := by unfold h;omega
  have hp : (4:ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : 1024*(2*C+4) < (h:ℝ) := hn.trans_le (Nat.cast_le.mpr (by unfold h;omega))
  have he : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  refine ⟨h,by unfold h;omega,hh,?_⟩
  refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀
    (show 0 ≤ size h by unfold size;positivity) (size_le h) 2)
      (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)) (by positivity) (by positivity)) ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_lt_exp]
  linarith only [quadratic hh,hp,hc,mul_lt_mul_of_pos_right h₁ (by linarith : 0 < (h:ℝ)),
    mul_le_mul_of_nonneg_left hp hc.le]

/-- Exact number of active labels for the fixed-mask example. -/
def sparse (h : ℕ) := 2^(h-1)

/-- Number of labels at a center for the random-mask example. -/
def dense (h : ℕ) := sparse h * 2^h

/-- The two counts scale as N/2 and N²/2. -/
theorem counts {h : ℕ} (hh : 0 < h) :
    0 < sparse h ∧ 0 < dense h ∧ 2*(sparse h:ℝ) = size h ∧
      2*(dense h:ℝ) = size h * size h := by
  have he : 2*(sparse h:ℝ) = size h := by
    rw [sparse,Nat.cast_pow,Nat.cast_ofNat,size,← pow_succ',Nat.sub_add_cancel hh]
  refine ⟨by unfold sparse;positivity,by unfold dense sparse;positivity,he,?_⟩
  rw [dense,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,he,size]

/-- A large enough fiber dilutes the auxiliary contributions. -/
theorem long_fiber (h d : ℕ) :
    ∃ s : ℕ, 0 < s ∧ d ≤ s ∧ ((h:ℝ)+1)/Real.sqrt s ≤ Real.exp (-size h/1024) := by
  let r := ((h:ℝ)+1)/Real.exp (-size h/1024)
  obtain ⟨n,hn⟩ := exists_nat_gt (r^2)
  let s := n+d+1
  have hs : 0 < s := Nat.succ_pos _
  have he : r < Real.sqrt s := Real.lt_sqrt_of_sq_lt
    (hn.trans_le (Nat.cast_le.mpr (by unfold s;omega)))
  refine ⟨s,hs,by unfold s;omega,?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact (div_le_iff₀' (by positivity : 0 < Real.exp (-size h/1024))).mp he.le

end Qatlib.Papers.QAOACSP16.MainResults.Arity
