/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# Relative entropy of positive finite slices

This module gives the relative-entropy chain rule for strictly positive finite
arrays. It keeps the original declaration names used by the fiber lift.
-/

@[expose] public section

namespace Qatlib.Concepts.FiniteProb.RelativeEntropy

set_option autoImplicit false

open Finset Real

variable {D : Type*} [Fintype D]

/-- Relative entropy of two strictly positive finite vectors, as an explicit sum. -/
noncomputable def kl {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * log (p i / q i)

/-- Total mass of one conditioning slice. -/
def sliceMass {X : Type*} [Fintype X] (α : D → X → ℝ) (d : D) : ℝ :=
  ∑ x, α d x

/-- Normalize one conditioning slice. -/
noncomputable def sliceCond {X : Type*} [Fintype X] (α : D → X → ℝ) (d : D) (x : X) : ℝ :=
  α d x / sliceMass α d

/-- Reindex a sum over joint coordinates as iterated sums. -/
lemma sum_dx {X : Type*} [Fintype X] (f : D → X → ℝ) :
    ∑ p : D × X, f p.1 p.2 = ∑ d, ∑ x, f d x := by
  rw [← univ_product_univ, sum_product']

omit [Fintype D] in
/-- A nonempty slice of a positive array has positive mass. -/
lemma sliceMass_pos {X : Type*} [Fintype X] [Nonempty X]
    (α : D → X → ℝ) (hα : ∀ d x, 0 < α d x) (d : D) : 0 < sliceMass α d := by
  unfold sliceMass
  exact sum_pos (fun x _ => hα d x) univ_nonempty

omit [Fintype D] in
/-- Split the joint log-ratio into mass and conditional log-ratios. -/
lemma log_slice_split {X : Type*} [Fintype X] [Nonempty X]
    (α β : D → X → ℝ) (hα : ∀ d x, 0 < α d x) (hβ : ∀ d x, 0 < β d x)
    (d : D) (x : X) :
    log (α d x / β d x) =
      log (sliceMass α d / sliceMass β d) +
        log (sliceCond α d x / sliceCond β d x) := by
  have hmα : sliceMass α d ≠ 0 := (sliceMass_pos α hα d).ne'
  have hmβ : sliceMass β d ≠ 0 := (sliceMass_pos β hβ d).ne'
  have hαeq : sliceMass α d * (α d x / sliceMass α d) = α d x :=
    mul_div_cancel₀ (α d x) hmα
  have hβeq : sliceMass β d * (β d x / sliceMass β d) = β d x :=
    mul_div_cancel₀ (β d x) hmβ
  have hrec : α d x / β d x =
      (sliceMass α d / sliceMass β d) *
        (sliceCond α d x / sliceCond β d x) := by
    unfold sliceCond
    calc
      α d x / β d x =
          (sliceMass α d * (α d x / sliceMass α d)) /
            (sliceMass β d * (β d x / sliceMass β d)) := by rw [hαeq, hβeq]
      _ = (sliceMass α d / sliceMass β d) *
            ((α d x / sliceMass α d) / (β d x / sliceMass β d)) := by
          rw [mul_div_mul_comm]
  have hmass_pos : 0 < sliceMass α d / sliceMass β d :=
    div_pos (sliceMass_pos α hα d) (sliceMass_pos β hβ d)
  have hcond_pos : 0 < sliceCond α d x / sliceCond β d x :=
    div_pos (div_pos (hα d x) (sliceMass_pos α hα d))
      (div_pos (hβ d x) (sliceMass_pos β hβ d))
  rw [hrec, log_mul hmass_pos.ne' hcond_pos.ne']

/-- Chain rule: joint relative entropy is the conditioning divergence plus the
weighted sum of the slice divergences. -/
theorem kl_chain {X : Type*} [Fintype X] [Nonempty X]
    (α β : D → X → ℝ) (hα : ∀ d x, 0 < α d x) (hβ : ∀ d x, 0 < β d x) :
    kl (fun p : D × X => α p.1 p.2) (fun p => β p.1 p.2) =
      kl (sliceMass α) (sliceMass β) +
        ∑ d, sliceMass α d * kl (sliceCond α d) (sliceCond β d) := by
  have hmα : ∀ d, 0 < sliceMass α d := fun d => sliceMass_pos α hα d
  unfold kl
  rw [sum_dx (fun d x => α d x * log (α d x / β d x))]
  have hbreak : ∀ d x, α d x * log (α d x / β d x) =
      α d x * log (sliceMass α d / sliceMass β d) +
        α d x * log (sliceCond α d x / sliceCond β d x) := by
    intro d x
    rw [log_slice_split α β hα hβ d x, mul_add]
  simp_rw [hbreak]
  have hsplit :
      ∑ d, ∑ x, (α d x * log (sliceMass α d / sliceMass β d) +
          α d x * log (sliceCond α d x / sliceCond β d x)) =
        (∑ d, ∑ x, α d x * log (sliceMass α d / sliceMass β d)) +
          ∑ d, ∑ x, α d x * log (sliceCond α d x / sliceCond β d x) := by
    simp_rw [sum_add_distrib]
  rw [hsplit]
  have hmass : ∑ d, ∑ x, α d x * log (sliceMass α d / sliceMass β d) =
      ∑ d, sliceMass α d * log (sliceMass α d / sliceMass β d) := by
    refine sum_congr rfl fun d _ => ?_
    unfold sliceMass
    rw [sum_mul]
  have hfib : ∑ d, ∑ x, α d x * log (sliceCond α d x / sliceCond β d x) =
      ∑ d, sliceMass α d * ∑ x, sliceCond α d x *
        log (sliceCond α d x / sliceCond β d x) := by
    refine sum_congr rfl fun d _ => ?_
    have hpt : ∀ x, α d x = sliceMass α d * sliceCond α d x := by
      intro x
      unfold sliceCond
      exact (mul_div_cancel₀ (α d x) (hmα d).ne').symm
    have hassoc : ∀ x, sliceMass α d * sliceCond α d x *
          log (sliceCond α d x / sliceCond β d x) =
        sliceMass α d * (sliceCond α d x *
          log (sliceCond α d x / sliceCond β d x)) := by
      intro x
      ring
    simp_rw [hpt, hassoc, ← mul_sum]
  rw [hmass, hfib]

/-- Nonnegative weights preserve a fiberwise factor `1 + δ`. -/
theorem weighted_fiber_bounds (δ : ℝ) (w a c j : D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hf : ∀ d, a d + c d ≤ (1 + δ) * j d) :
    (∑ d, w d * a d) + ∑ d, w d * c d ≤ (1 + δ) * ∑ d, w d * j d := by
  have hpoint : ∀ d, w d * a d + w d * c d ≤ (1 + δ) * (w d * j d) := by
    intro d
    calc
      w d * a d + w d * c d = w d * (a d + c d) := by ring
      _ ≤ w d * ((1 + δ) * j d) := mul_le_mul_of_nonneg_left (hf d) (hw d)
      _ = (1 + δ) * (w d * j d) := by ring
  calc
    (∑ d, w d * a d) + ∑ d, w d * c d
        = ∑ d, (w d * a d + w d * c d) := by rw [sum_add_distrib]
    _ ≤ ∑ d, (1 + δ) * (w d * j d) := sum_le_sum fun d _ => hpoint d
    _ = (1 + δ) * ∑ d, w d * j d := by rw [← mul_sum]

end Qatlib.Concepts.FiniteProb.RelativeEntropy
