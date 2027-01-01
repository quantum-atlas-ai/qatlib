/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Constraint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A replacement segment budget for the Appendix F expression
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace


/-- Half of the excluded boundary time. It scales linearly
with the available number of segments and is defined even
when the commutator vanishes. -/
def safeTime (F G : Matrix (Fin D) (Fin D) ℂ) (M : ℝ) :=
  M/(8*(‖F‖+3*‖F-G‖/2))

/-- A feasible choice controls the same scalar upper-bound
shape used in Appendix F, with explicit dependence on the
endpoint norms. -/
theorem feasible_shape {M : ℝ} (hm : 0 < M) (hg : 0 < gap) (h : F ≠ G) :
    0 < safeTime F G M ∧ (‖F‖+3*‖F-G‖/2)*safeTime F G M < M/4 ∧
    errorBound ‖F-G‖ ‖pfComm F G‖ M gap (safeTime F G M) ≤
      32*(‖F‖+3*‖F-G‖/2)*‖F-G‖^2/(M*gap^3) := by
  have hp : 0 < ‖F-G‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ha : 0 < ‖F‖+3*‖F-G‖/2 := by positivity
  have ht : 0 < safeTime F G M := by unfold safeTime; positivity
  have hr : (‖F‖+3*‖F-G‖/2)*safeTime F G M < M/4 := by
    rw [safeTime,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_pos hm ha]
  have he := endpoint_linear hm h ht hr.le
  refine ⟨ht,hr,?_⟩
  unfold errorBound depthBound
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl _) he.le) 2) ht.le)
    (by positivity)).trans_eq ?_
  unfold safeTime
  field_simp
  ring

/-- Rounding the replacement segment budget upwards
keeps the same ratio of evolution time to segments and
meets any positive target for the scalar expression. -/
theorem feasible_budget (hg : 0 < gap) (hε : 0 < ε) (h : F ≠ G) :
    ∃ M : ℕ, 0 < M ∧
      (M:ℝ) < 32*(‖F‖+3*‖F-G‖/2)*‖F-G‖^2/(gap^3*ε) + 1 ∧
      0 < safeTime F G M ∧ (‖F‖+3*‖F-G‖/2)*safeTime F G M < (M:ℝ)/4 ∧
      errorBound ‖F-G‖ ‖pfComm F G‖ M gap (safeTime F G M) ≤ ε := by
  let x := 32*(‖F‖+3*‖F-G‖/2)*‖F-G‖^2/(gap^3*ε)
  have hp : 0 < ‖F-G‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hx : 0 < x := by unfold x; positivity
  have hm : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  obtain ⟨ht,ha,hb⟩ := feasible_shape (by exact_mod_cast hm : 0 < (⌈x⌉₊:ℝ)) hg h
  refine ⟨⌈x⌉₊,hm,Nat.ceil_lt_add_one hx.le,ht,ha,hb.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have he := Nat.le_ceil x
  unfold x at he
  rw [div_le_iff₀ (by positivity)] at he
  linarith only [he]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
