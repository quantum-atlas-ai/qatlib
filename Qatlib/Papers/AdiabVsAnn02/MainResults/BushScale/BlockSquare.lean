/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completing the two scalar squares of a certified root pair
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace Front

/-- Quadratic form on the current pair after the preceding eliminations. -/
def value (w : Front) (X Y : ℝ) :=
  ((w.x:ℝ)*X^2+2*w.y*X*Y+w.z*Y^2)/w.q

/-- Contribution to subtract from the following pair after elimination. -/
def correction (w : Front) (U V : ℝ) :=
  ((w.z:ℝ)*U^2-2*w.y*U*V+w.x*V^2)/w.d

/-- First scalar coordinate after completing both squares. -/
def row₀ (w : Front) (X Y U : ℝ) := X+((w.y:ℝ)*Y-w.q*U)/w.x

/-- Second scalar coordinate after completing both squares. -/
def row₁ (w : Front) (Y U V : ℝ) := Y-((w.x:ℝ)*V-w.y*U)/w.d

/-- The two triangular coordinates diagonalize the pair while passing
the exact Schur correction to the following layer. -/
theorem square (w : Front) (hq : (w.q:ℝ) ≠ 0) (hx : (w.x:ℝ) ≠ 0)
    (hd : (w.d:ℝ) ≠ 0) (he : w.x*w.z-w.y^2 = w.q*w.d) (X Y U V : ℝ) :
    w.value X Y-2*(X*U+Y*V)+w.correction U V =
      ((w.x:ℝ)/w.q)*(w.row₀ X Y U)^2+((w.d:ℝ)/w.x)*(w.row₁ Y U V)^2 := by
  have hf : (w.x:ℝ)*w.z-(w.y:ℝ)^2 = (w.q:ℝ)*w.d := by exact_mod_cast he
  have hz : (w.z:ℝ) = ((w.q:ℝ)*w.d+(w.y:ℝ)^2)/w.x := by
    rw [eq_div_iff hx]
    linarith only [hf]
  unfold value correction row₀ row₁
  rw [hz]
  field_simp
  ring

end Front

namespace BlockTest

/-- Physical bond in scaled coordinates. -/
def bond (C : BlockTest n) (i : Fin n) := ((C.b:ℝ)-C.a)*edge n i

/-- Its exact square is the integer entry in the recurrence. -/
theorem bond_square (C : BlockTest n) (i : Fin n) : C.bond i ^ 2 = (C.link i:ℝ) := by
  have hp : 0 ≤ (n:ℝ)-i.val := sub_nonneg.mpr (by exact_mod_cast i.isLt.le)
  rw [bond,mul_pow,edge,Real.sq_sqrt (mul_nonneg (by positivity) hp),link]
  push_cast
  ring

/-- Layer quadratic form before elimination. -/
def raw (C : BlockTest n) (j : Fin (n+1)) (X Y : ℝ) :=
  (C.first j:ℝ)*X^2+2*C.cross*X*Y+C.second*Y^2

/-- At weight zero the denominator is one and no correction is present. -/
theorem raw_zero (C : BlockTest n) (x y : ℝ) :
    C.raw 0 x y = (C.run 0).value x y := by
  simp [raw,Front.value,run]

/-- At each subsequent weight the raw form is the sum of the updated
block and the correction passed from the preceding weight. -/
theorem raw_next {C : BlockTest n} (h : C.Accepted) (i : Fin n) (X Y : ℝ) :
    C.raw i.succ X Y = (C.run i.succ).value X Y+
      (C.run i).correction (C.bond i*X) (C.bond i*Y) := by
  have hd : ((C.run i.val).d:ℝ) ≠ 0 := (regular h i.castSucc).2.2
  have hh := C.bond_square i
  rw [raw,Front.value,Front.correction,Fin.val_succ,run,advance]
  dsimp only
  push_cast
  rw [← hh]
  field_simp
  ring

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
