/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Output
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section

/-!
# A single symbolic input family for each occurrence bound

The variables indexed by Bool and the coefficient number carry the two
integer tables. The remaining univariate indeterminate is reserved for
the fixed lower cosine endpoint.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial
open Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

/-- One input cell identifies a table and a coefficient. -/
abbrev Cell := Bool × ℕ

/-- Integer expressions in the input cells. -/
abbrev Parameters := FreeCommRing Cell

/-- A final sign test has polynomial dependence on the endpoint. -/
abbrev Test := Parameters[X]

/-- The degree-d generic table in the real coordinate to be eliminated. -/
def template (d : ℕ) (b : Bool) : Test[X] :=
  ∑ i ∈ Finset.range (d+1), C (C (FreeCommRing.of (b,i) : Parameters)) * X ^ i

/-- The symbolic squared score. -/
def squareTemplate (d : ℕ) : Test[X] := (1 - X^2) * (template d false)^2

/-- The table entries of an instance. Positions above the degree cap vanish. -/
def cells {n : ℕ} (D : ℕ) (A : E3Instance n) (j : Cell) : ℤ :=
  (if j.1 then slope D A else wave D A).coeff j.2

/-- Substitute the integer input cells, leaving the endpoint variable. -/
def instantiate (a : Cell → ℤ) : Test →+* ℤ[X] := mapRingHom (FreeCommRing.lift a)

/-- Real specialization is used for the semantic specification only. -/
def specialize (a : Cell → ℤ) (c : ℝ) : Test →+* ℝ :=
  (eval₂RingHom (algebraMap ℤ ℝ) c).comp (instantiate a)

/-- The symbolic endpoint reads back exactly. -/
theorem specialize_X (a : Cell → ℤ) (c : ℝ) : specialize a c X = c := by
  simp [specialize, instantiate]

/-- Each symbolic cell reads back the corresponding signed integer. -/
theorem specialize_cell (a : Cell → ℤ) (c : ℝ) (j : Cell) :
    specialize a c (C (FreeCommRing.of j)) = (a j : ℝ) := by
  change ((C (FreeCommRing.of j)).map (FreeCommRing.lift a)).eval₂ (algebraMap ℤ ℝ) c = _
  rw [Polynomial.map_C, FreeCommRing.lift_of, eval₂_C]
  rfl

/-- Specialization reconstructs a polynomial even when its leading
coefficients vanish on this input. -/
theorem template_eq {p : ℤ[X]} {d : ℕ} (b : Bool) (a : Cell → ℤ) (c : ℝ)
    (h : ∀ i, a (b,i) = p.coeff i) (hd : p.natDegree ≤ d) :
    (template d b).map (specialize a c) = toReal p := by
  have e := congrArg toReal (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd))
  refine Eq.trans ?_ e.symm
  simp only [template, toReal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, specialize_cell, h, algebraMap_int_eq,
    Int.coe_castRingHom]

variable {n D : ℕ} {A : E3Instance n}

/-- The template for the derivative is the cleared physical derivative. -/
theorem template_slope (hb : A.BoundedOccurrence D) :
    (template (order D) true).map (specialize (cells D A) (endpoint D)) =
      toReal (slope D A) :=
  template_eq true _ _ (fun _ => rfl) (slope_degree hb)

/-- The template for the sign of the selected branch. -/
theorem template_wave (hb : A.BoundedOccurrence D) :
    (template (order D) false).map (specialize (cells D A) (endpoint D)) =
      toReal (wave D A) :=
  template_eq false _ _ (fun _ => rfl) (wave_degree hb)

/-- The template for the global ranking. -/
theorem template_square (hb : A.BoundedOccurrence D) :
    (squareTemplate (order D)).map (specialize (cells D A) (endpoint D)) =
      toReal (square D A) := by
  rw [squareTemplate, Polynomial.map_mul, Polynomial.map_pow, template_wave hb,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
  simp only [toReal, square, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X]

/-- For fixed D, all instances share the same finite sign program. The
only remaining real input to a test is the fixed cosine endpoint. -/
theorem symbolic (D : ℕ) (hd : 0 < D) :
    ∃ (t : Finset Test) (read : (↥t → Ordering) → Code (order D)),
      ∀ {n : ℕ} (A : E3Instance n), A.BoundedOccurrence D →
        valid D A (read (observations t (specialize (cells D A) (endpoint D)))) := by
  obtain ⟨t,read,h⟩ := code_table (order D) (X : Test) (template (order D) true)
    (template (order D) false) (squareTemplate (order D))
  refine ⟨t,read,?_⟩
  intro n A hb
  specialize h (specialize (cells D A) (endpoint D))
  rw [specialize_X, template_slope hb, template_wave hb, template_square hb] at h
  exact h (valid_exists hb hd)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
