/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Links
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaled physical energy as a sum of three nonnegative contributions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}

/-- Diagonal energy of one layer with its exact root penalty. -/
def layer (n : ℕ) (s β : ℝ) (i : ℕ) (v : ℝ × ℝ) :=
  weight n s β i*mass₂ v + penalty n s i*deviation (axisRatio n s i) v^2

/-- Kinetic energy of both chains on one edge. -/
def link (n : ℕ) (s : ℝ) (i : ℕ) (v w : ℝ × ℝ) :=
  tension n s i/mesh n^2*mass₂ (w-v)

/-- Scaled energy with an arbitrary dimensionless additive constant. -/
def form (n : ℕ) (s β : ℝ) (F : ℕ → ℝ × ℝ) :=
  (∑ i ∈ range (n+1), layer n s β i (F i))+
  ∑ i ∈ range n, link n s i (F i) (F (i+1))

/-- The unscaled physical energy consists of the sum of local ground
energies, excitation penalties, and the signed transverse coupling. -/
theorem physical (hs : s < 1) (n : ℕ) (F : ℕ → ℝ × ℝ) :
    mean (vector n F) (bushHLam n 1 s) =
      (∑ i ∈ range (n+1), (block n i s*mass₂ (F i)+
        rootHop n s/axisRatio n s i*deviation (axisRatio n s i) (F i)^2))-
        (1-s)*∑ i ∈ range n, edge n i*pair₂ (F i) (F (i+1)) := by
  rw [StrongField.form,transverse,vector_total,total,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range
      (fun i => block n i s*mass₂ (F i)+
        rootHop n s/axisRatio n s i*deviation (axisRatio n s i) (F i)^2),
    mul_sum,← sum_add_distrib]
  exact congrArg (· - _) (sum_congr rfl fun i _ => local_form hs i (F i).1 (F i).2)

/-- Exact relation between the scaled form and the mean of the
physical matrix, for every vector including unnormalized ones. -/
theorem form_eq (hs : s < 1) (n : ℕ) (β : ℝ) (F : ℕ → ℝ × ℝ) :
    form n s β F =
      (mean (vector n F) (bushHLam n 1 s)-baseline n s*total n F)/core n + β*total n F := by
  have he : (∑ i ∈ range n, link n s i (F i) (F (i+1))) =
      (∑ i ∈ range n, drive s*edge n i*mass₂ (F (i+1)-F i))/core n := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [link,tension_eq,div_mul_eq_mul_div]
  rw [form,he,gradient,physical hs]
  have hl : (∑ i ∈ range (n+1), layer n s β i (F i)) =
      ((∑ i ∈ range (n+1), (block n i s*mass₂ (F i)+
        rootHop n s/axisRatio n s i*deviation (axisRatio n s i) (F i)^2))-
        (∑ i ∈ range (n+1), drive s*(prevEdge n i+edge n i)*mass₂ (F i))-
        baseline n s*total n F)/core n + β*total n F := by
    rw [total,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [layer,weight,penalty]
    ring
  rw [hl]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
