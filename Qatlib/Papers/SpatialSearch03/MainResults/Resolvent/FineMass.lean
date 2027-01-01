/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineRoots
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecularSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The two central overlaps and their secular derivatives with explicit errors

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ x ε : ℝ} {w i : V n d}

/-- Positive energies in the four-width window and all negative roots
are off the pole set. -/
theorem Fine.no_pole (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4) (hn : x ≠ 0)
    (m : V n d) : γ * energy m ≠ γ*x := by
  apply (mul_right_injective₀ a.rate.ne').ne
  by_cases h : m = 0
  · rw [h,energy_zero]
    exact hn.symm
  · exact (a.tuned.inside (x:=x) (by norm_num;exact hx) m
      (mem_erase.mpr ⟨h,mem_univ _⟩)).ne'

/-- Uniform control of the scaled derivative, equivalently the
reciprocal squared overlap with the uniform initial state. -/
theorem Fine.scaled_slope (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4)
    (hn : x ≠ 0) (hf : secular γ n d (γ*x) = 1) :
    |(n:ℝ)^d * (γ*x)^2 * slope γ n d (γ*x) - 2| ≤ 132*ε := by
  rw [slope_split a.rate hn]
  have hr := a.root_square hx hn hf
  have hs := apply_width_error (by linarith [a.small] : 0 ≤ 6*ε)
    a.scale hx (a.slope_error hx)
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The normalized energy measurement has probability within 66ε of
one half at either central eigenstate. -/
theorem Fine.mass_error (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4)
    (hn : x ≠ 0) (hf : secular γ n d (γ*x) = 1) (he : level γ w i = γ*x) :
    |mass γ w i - 1/2| ≤ 66 * ε := by
  have hm := mass_nonneg γ w i
  have hu : mass γ w i ≤ 1 :=
    (single_le_sum (f := mass γ w) (fun _ _ => mass_nonneg _ _ _)
      (mem_univ i)).trans_eq (mass_sum γ w)
  have hp := mass_slope (γ:=γ) (w:=w) (i:=i) (fun m => by rw [he];exact a.no_pole hx hn m)
  rw [he] at hp
  have hs := mul_le_mul_of_nonneg_right (a.scaled_slope hx hn hf) hm
  rw [← abs_of_nonneg hm,← abs_mul,abs_of_nonneg hm,sub_mul,hp] at hs
  have h := hs.trans (mul_le_of_le_one_right (by linarith [a.small]) hu)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩

/-- Multiplying a central overlap by the absolute spectral displacement
gives the coefficient of a single phase in the measured amplitude. -/
theorem Fine.coefficient_error (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4)
    (hn : x ≠ 0) (hf : secular γ n d (γ*x) = 1) (he : level γ w i = γ*x) :
    |(|x| * width n d) * mass γ w i - 1/2| ≤ 102 * ε := by
  have hm := mass_nonneg γ w i
  have hu : mass γ w i ≤ 1 :=
    (single_le_sum (f := mass γ w) (fun _ _ => mass_nonneg _ _ _)
      (mem_univ i)).trans_eq (mass_sum γ w)
  have hs := mul_le_mul (a.root_error hx hn hf) hu hm (by linarith [a.small])
  rw [mul_one,← abs_of_nonneg hm,← abs_mul,sub_mul,one_mul] at hs
  obtain ⟨ha,hb⟩ := abs_le.mp (a.mass_error hx hn hf he)
  obtain ⟨hc,hd⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
