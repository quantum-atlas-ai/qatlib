/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Flip

@[expose] public section

/-!
# Contractions at the terminal spin

An even aligned input gives the total mass. An odd aligned input
computes the preceding column, and the two unmatched inputs can be
combined into one by simultaneous reversal of all spins.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Four

/-- Pure aligned even input, with imaginary sum a. -/
def even (a : ℝ) : Four ℝ := ⟨a,0,0,0⟩

/-- Pure aligned odd input, with real difference a. -/
def odd (a : ℝ) : Four ℝ := ⟨0,a,0,0⟩

theorem zero_sum (L : Chain) (t : ℕ) :
    L.sum t (Four.mk 0 0 0 0).source = 0 := by
  have he (x : Site) : (Four.mk 0 0 0 0).source x = 0 := by
    rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;> simp [source]
  simp [Chain.sum,he]

theorem odd_scale (L : Chain) (t : ℕ) (a : ℝ) :
    L.sum t (odd a).source = (a:ℂ) * L.sum t Input.boundary.source := by
  rw [← Chain.scale]
  congr 1
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [odd,source,Input.boundary] <;> ring

theorem plus_twice (L : Chain) (t : ℕ) (a : ℝ) :
    L.sum t (plus a).source + L.sum t (plus a).source = L.sum t (plus (2*a)).source := by
  rw [← two_mul,← Chain.scale]
  congr 1
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    norm_num [source,plus]

end Four

namespace Input

variable (P : Input)

/-- Normalization for any prefix of the triangular chain. -/
theorem even_sum (t : ℕ) (a : ℝ) :
    (P.tilt P.initial).sum t (Four.even a).source = Complex.I * a := by
  induction t with
  | zero =>
    rw [Chain.sum_zero,Four.apply_empty]
    apply Complex.ext <;> simp [Four.apply,Drive.start,Four.even]
  | succ t ih =>
    rw [transport]
    simp only [twist,Four.even,Four.rotate,Four.aligned,Four.pos,Four.neg,
      Four.plus,Four.minus,initial,Field.decay,mul_zero,add_zero,
      sub_zero,neg_zero,one_mul,zero_mul,Four.zero_sum]
    exact ih

/-- Combined scale of the unmatched pair at the last site. -/
def kick (t : ℕ) := -(P.drive.s t * (P.initial t).l)

/-- The root has a single nontrivial mismatch branch after combining
its orientations. -/
def root (t : ℕ) :=
  P.drive.scan t (P.adjust P.initial t false) (Four.plus (P.kick t))

/-- Forward rotation of the initial boundary. -/
theorem twist_boundary (t : ℕ) :
    P.twist t boundary = ⟨0,P.drive.c t,0,-P.drive.s t⟩ := by
  simp [twist,boundary,Four.rotate,drive]

theorem aligned_boundary (t : ℕ) :
    (P.twist t boundary).aligned (P.initial t) = Four.odd (P.drive.c t) := by
  rw [twist_boundary]
  simp [initial,Field.decay,Four.aligned,Four.odd]

theorem positive_boundary (t : ℕ) :
    (P.twist t boundary).pos ((P.initial t).l/2) = Four.plus (P.kick t/2) := by
  rw [twist_boundary,Four.pos,kick]
  congr 1
  ring

theorem negative_boundary (t : ℕ) :
    (P.twist t boundary).neg ((P.initial t).r/2) = Four.minus (-(P.kick t/2)) := by
  rw [twist_boundary,Four.neg,kick]
  congr 1
  simp only [initial,Field.decay]
  ring

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
