/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockArithmetic
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TerminalBound
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Variational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real scalar pivots of the certified block elimination
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace BlockTest
variable {C : BlockTest n}

/-- Zero-based indexing with two successive entries at each weight. -/
def index (i : Site n) := 2*i.2.val+i.1.val

/-- Flattening a pair of coordinates is injective. -/
theorem index_injective : Function.Injective (index (n := n)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  simp only [index] at h
  exact Prod.ext (show a = b from Fin.ext (by omega)) (show i = j from Fin.ext (by omega))

/-- Real diagonal coefficients after elimination of the ordinary bond
and then the root cross term. -/
def pivot (C : BlockTest n) (i : Site n) : ℝ :=
  let w := C.run i.2
  if i.1 = 0 then (w.x:ℝ)/w.q else (w.d:ℝ)/w.x

/-- Both input factors of an accepted sign condition are nonzero. -/
theorem nonzero {x y : ℤ} {b : Bool} (h : sign x y b = true) :
    (x:ℝ) ≠ 0 ∧ (y:ℝ) ≠ 0 := by
  have he : x*y ≠ 0 := by
    cases b <;> simp [sign] at h <;> omega
  exact ⟨by exact_mod_cast left_ne_zero_of_mul he,by exact_mod_cast right_ne_zero_of_mul he⟩

/-- Translate an integer sign check into the sign of a real quotient. -/
theorem quotient {x y : ℤ} {b : Bool} (h : sign x y b = true) :
    if b then (x:ℝ)/y < 0 else 0 < (x:ℝ)/y := by
  have hy := (nonzero h).2
  have he : (x:ℝ)/y = (x:ℝ)*y/(y:ℝ)^2 := by field_simp
  rw [he]
  cases b
  · have hh : 0 < x*y := by simpa [sign] using h
    exact div_pos (by exact_mod_cast hh) (sq_pos_of_ne_zero hy)
  have hh : x*y < 0 := by simpa [sign] using h
  exact div_neg_of_neg_of_pos (by exact_mod_cast hh) (sq_pos_of_ne_zero hy)

/-- The denominators coming from both pivots are nonzero. -/
theorem regular (h : C.Accepted) (i : Fin (n+1)) :
    ((C.run i).q:ℝ) ≠ 0 ∧ ((C.run i).x:ℝ) ≠ 0 ∧ ((C.run i).d:ℝ) ≠ 0 :=
  ⟨(nonzero (signs h i).1).2,(nonzero (signs h i).1).1,(nonzero (signs h i).2).1⟩

/-- The checker certifies the sign of the corresponding diagonal coefficient. -/
theorem pivot_sign (h : C.Accepted) (i : Site n) :
    if C.negative (index i) then C.pivot i < 0 else 0 < C.pivot i := by
  rcases i with ⟨a,i⟩
  fin_cases a
  · exact quotient (signs h i).1
  exact quotient (signs h i).2

/-- Strict negativity at a designated coordinate. -/
theorem neg (h : C.Accepted) (i : Site n) (hi : C.negative (index i) = true) :
    C.pivot i < 0 := by simpa only [hi,ite_true] using pivot_sign h i

/-- Strict positivity at every other coordinate. -/
theorem pos (h : C.Accepted) (i : Site n) (hi : C.negative (index i) = false) :
    0 < C.pivot i := by simpa only [hi,Bool.false_eq_true,ite_false] using pivot_sign h i

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
