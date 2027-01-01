/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Elementary truncated harmonic estimates for a moving cutoff

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]


variable {γ t : ℝ} {r : ℕ} {w : V n 2}

omit [NeZero n] in
theorem harmonic_tail_sq (hs : r < n) :
    (∑ s ∈ Icc (r+1) n, (s:ℝ)⁻¹)^2 ≤ (n:ℝ) * (2/((r:ℝ)+1)) := by
  let F := fun s : ℕ => -2 / (s:ℝ)
  have hx : ∀ s ∈ Icc (r+1) n, ((s : ℝ)⁻¹)^2 ≤ F (s+1) - F s := by
    intro s h
    have hu : 1 ≤ (s:ℝ) := by
      exact_mod_cast (show 1 ≤ s by have := (mem_Icc.mp h).1;omega)
    have hp := zero_lt_one.trans_le hu
    unfold F
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have h1 := sum_le_sum hx
  rw [sum_Icc_sub (f := F) (show r+1 ≤ n from hs)] at h1
  have h2 : F (n+1) - F (r+1) ≤ 2 / ((r:ℝ)+1) := by
    have hh : F (n+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    have he : F (r+1) = -(2 / ((r:ℝ)+1)) := by simp [F,neg_div]
    linarith
  have h := sum_mul_sq_le_sq_mul_sq (Icc (r+1) n) (fun _ => (1:ℝ)) fun s => (s:ℝ)⁻¹
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc] at h
  exact h.trans (mul_le_mul (by exact_mod_cast (show n+1-(r+1) ≤ n by omega))
    (h1.trans h2) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

omit [NeZero n] in
theorem harmonic_tail (hs : r < n) (hg : 1024 ≤ γ) (h : (n:ℝ) ≤ γ * ((r:ℝ)+1)) :
    ∑ s ∈ Icc (r+1) n, (s:ℝ)⁻¹ ≤ γ/12 := by
  have hx : (n:ℝ) * (2/((r:ℝ)+1)) ≤ 2 * γ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith [(harmonic_tail_sq hs).trans hx]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
