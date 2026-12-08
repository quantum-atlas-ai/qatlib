/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Fourier contraction for the scalar unitary group

A point-mass counterexample to the general Fourier contraction criterion in
[DallAraEtAl2026], Appendix C, equation (C12) on physical page 12 of the
[fixed arXiv edition](https://arxiv.org/pdf/2603.08948v2#page=12).
Two circle points with distinct phases and positive weights give a sufficient
condition for contraction of the defining character.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace Qatlib.Papers.RandomLayers26.MainResults.CircleModes

/-- The closed support of a circle point mass is exactly its atom. -/
theorem dirac_support (z : Circle) : (Measure.dirac z).support = {z} := by
  ext x
  constructor
  · intro hx
    by_contra h
    have hu : ({z} : Set Circle)ᶜ ∈ nhds x :=
      isClosed_singleton.isOpen_compl.mem_nhds h
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ hu
    simp at hpos
  · intro hx
    have h : x = z := hx
    subst x
    apply (Measure.mem_support_iff_forall z).mpr
    intro u hu
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hu)]
    exact zero_lt_one

/-- A point law has dense generated subgroup and a unit-modulus scalar Fourier mode. -/
theorem dense_dirac_mode :
    ∃ z : Circle,
      Dense ((Subgroup.closure (Measure.dirac z).support : Subgroup Circle) : Set Circle) ∧
      ∀ n : ℕ, ‖∫ w : Circle, (w : ℂ) ∂(Measure.dirac (z ^ n))‖ = 1 := by
  let a : AddCircle (1 : ℝ) := (Real.sqrt 2 : ℝ)
  let z := AddCircle.toCircle a
  have ha : DenseRange (fun n : ℤ => n • a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have hc : Function.Surjective (@AddCircle.toCircle (1 : ℝ)) := by
    intro w
    obtain ⟨t, ht⟩ :=
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective w
    exact ⟨t, (AddCircle.homeomorphCircle_apply one_ne_zero t).symm.trans ht⟩
  have he : (fun n : ℤ => z ^ n) = (AddCircle.toCircle ∘ fun n : ℤ => n • a) := by
    funext n
    exact (AddCircle.toCircle_zsmul a n).symm
  have hd : Dense (Set.range (fun n : ℤ => z ^ n)) := by
    rw [he]
    exact hc.denseRange.comp ha AddCircle.continuous_toCircle
  refine ⟨z, ?_, ?_⟩
  · rw [dirac_support, ← Subgroup.zpowers_eq_closure]
    change Dense (Set.range (fun n : ℤ => z ^ n))
    exact hd
  · intro n
    simp only [MeasureTheory.integral_dirac, Circle.norm_coe]

/-- The scalar two-point Fourier average loses squared modulus by the separation term. -/
theorem two_point_norm_sq (z w : Circle) (p : ℝ) :
    ‖(p : ℂ) * (z : ℂ) + ((1 - p : ℝ) : ℂ) * (w : ℂ)‖ ^ 2 =
      1 - p * (1 - p) * ‖(z : ℂ) - (w : ℂ)‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq]
  calc
    _ = p * Complex.normSq z + (1 - p) * Complex.normSq w -
        p * (1 - p) * Complex.normSq ((z : ℂ) - (w : ℂ)) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = _ := by
      rw [Circle.normSq_coe z, Circle.normSq_coe w]
      ring

/-- Different phases of positive weights strictly contract the corresponding scalar mode. -/
theorem two_point_contracts (z w : Circle) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hzw : z ≠ w) :
    ‖(p : ℂ) * (z : ℂ) + ((1 - p : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
  have hn : 0 < ‖(z : ℂ) - (w : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne hzw))
  have hi := mul_pos (mul_pos hp (sub_pos.mpr hp')) (pow_pos hn 2)
  have hsq := two_point_norm_sq z w p
  by_contra! h
  have h₀ : 0 ≤ ‖(p : ℂ) * (z : ℂ) + ((1 - p : ℝ) : ℂ) * (w : ℂ)‖ :=
    norm_nonneg _
  nlinarith

end Qatlib.Papers.RandomLayers26.MainResults.CircleModes
