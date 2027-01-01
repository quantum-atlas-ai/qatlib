/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Transcript
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Verification
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.TableMargin

@[expose] public section

/-!
# Coordinates and rounding targets of the printed row

The table certificate is compared directly with the twenty-two
component inequalities used in the earlier conditional result.
The input and the targets use different denominators.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Hyper.Padding Message Definitions

namespace Ball

/-- The entire interval fits within one unit of a seven-place target. -/
def near (x : Ball) (d : ℤ) : Prop :=
  |((x.p:ℤ)-x.n)*10000000-d*unit| + x.r*10000000 ≤ (unit:ℤ)

instance (x : Ball) (d : ℤ) : Decidable (x.near d) := by unfold near; infer_instance

/-- The signed integer test implies the real coordinate inequality. -/
theorem Holds.close {x : Ball} {a : ℝ} {d : ℤ} (hx : x.Holds a) (h : x.near d) :
    |a - (d:ℝ)/10000000| ≤ 1/10000000 := by
  have hs : |((x.p:ℝ)-x.n)*10000000-(d:ℝ)*unit| + x.r*10000000 ≤ (unit:ℝ) := by
    unfold near at h
    exact_mod_cast h
  rw [Holds,center,abs_le] at hx
  rw [← le_sub_iff_add_le,abs_le] at hs
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ unit_real_pos <;> linarith

end Ball

namespace Printed

private theorem beta_eq (i : Fin 11) : tableBeta i = (beta i:ℝ)/10000 := by
  fin_cases i <;> rfl

private theorem gamma_eq (i : Fin 11) : tableGamma i = (gamma i:ℝ)/10000 := by
  fin_cases i <;> rfl

/-- These are exactly the angles in the previous threshold theorem. -/
theorem angles : table.Angles (Input.physical tableBeta tableGamma) 11 := by
  intro i hi
  simp only [Input.physical,dite_eq_left hi,beta_eq,gamma_eq]
  have hb := Ball.holds_ratio (beta i) 10000 (by decide)
  have hg := Ball.holds_ratio (gamma i) 10000 (by decide)
  rw [Nat.cast_ofNat] at hb hg
  exact ⟨hb,hg⟩

private def x (i : Fin 11) : ℤ :=
  ![-292635,879105,1918482,2711017,3408709,4335027,
    5705215,7266811,8591950,9452378,9876068] i

private def y (i : Fin 11) : ℤ :=
  -(![1235330,1549588,1501611,1321102,1362794,1684063,
    1969398,1863127,1362840,744105,255362] i : ℕ)

private theorem close :
    ∀ i : Fin 11, (table.value 11 i).1.near (x i) ∧
      (table.value 11 i).2.near (y i) := by decide +kernel

private theorem y_eq (i : Fin 11) : yTarget i = (y i:ℝ)/10000000 := by
  simp only [yTarget,y,Int.cast_neg,Int.cast_natCast]

/-- The eleven local replays imply the exact hypothesis used by
the earlier table-margin theorem. -/
theorem enclosure (checks : ∀ t < 11, table.Valid t ∧ table.Replays t (table.root t)) :
    rowEnclosed := by
  intro i
  have h := Table.enclose tableBeta tableGamma angles checks i
  rw [y_eq]
  exact ⟨h.1.close (close i).1,h.2.close (close i).2⟩

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
