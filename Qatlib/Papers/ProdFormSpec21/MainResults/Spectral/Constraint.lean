/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Feasibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Optimization on the actual small-step interval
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


/-- A single linear term of the scalar cost is below the
endpoint distance throughout the entire admissible interval. -/
theorem endpoint_linear {M : ℝ} (hm : 0 < M) (h : F ≠ G) (ht : 0 < t)
    (hr : (‖F‖+3*‖F-G‖/2)*t ≤ M/4) :
    3*‖pfComm F G‖*t/(2*M) < ‖F-G‖ := by
  have hp : 0 < ‖F-G‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (endpoint_comm F G) ht.le,
    mul_le_mul_of_nonneg_right hr hp.le, mul_pos hm hp, mul_pos (sq_pos_of_pos hp) ht]

/-- The scalar shape used in Appendix F is strictly decreasing
whenever the time-dependent contribution stays below the
positive offset. This includes vanishing commutators. -/
theorem shape_decreases {D C M : ℝ} (hm : 0 < M) (hd : 0 < D) (hc : 0 ≤ C)
    (hs : 0 < s) (hst : s < t) (he : 3*C*t/(2*M) < D) :
    depthBound D C M t < depthBound D C M s := by
  have ht := hs.trans hst
  have hs' : 3*C*s/(2*M) < D :=
    lt_of_le_of_lt (by gcongr) he
  have hl : 3*C*s/(2*M)*(3*C*t/(2*M)) < D*D :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs'.le he (by positivity) hd
  have heq : depthBound D C M s - depthBound D C M t =
      (t-s)*(D*D-3*C*s/(2*M)*(3*C*t/(2*M)))/(s*t) := by
    unfold depthBound
    field_simp
    ring
  rw [← sub_pos,heq]
  exact div_pos (mul_pos (sub_pos.mpr hst) (sub_pos.mpr hl)) (mul_pos hs ht)

/-- With distinct endpoints the Appendix F expression strictly
decreases even up to the excluded right endpoint of the
small-step interval. -/
theorem physical_decrease {M : ℝ} (hm : 0 < M) (hg : 0 < gap) (h : F ≠ G)
    (hs : 0 < s) (hst : s < t) (hr : (‖F‖+3*‖F-G‖/2)*t ≤ M/4) :
    errorBound ‖F-G‖ ‖pfComm F G‖ M gap t <
      errorBound ‖F-G‖ ‖pfComm F G‖ M gap s :=
  div_lt_div_of_pos_right (shape_decreases hm (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    (norm_nonneg _) hs hst (endpoint_linear hm h (hs.trans hst) hr)) (by positivity)

/-- Every admissible time admits a strictly better one for
the displayed upper-bound shape. This says nothing about the
minimizer of a measured physical error. -/
theorem no_feasible_minimum {M : ℝ} (hm : 0 < M) (hg : 0 < gap) (h : F ≠ G)
    (hs : 0 < s) (hr : (‖F‖+3*‖F-G‖/2)*s < M/4) :
    ∃ t > s, (‖F‖+3*‖F-G‖/2)*t < M/4 ∧
      errorBound ‖F-G‖ ‖pfComm F G‖ M gap t <
        errorBound ‖F-G‖ ‖pfComm F G‖ M gap s := by
  have hp : 0 < ‖F-G‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ha : 0 < ‖F‖+3*‖F-G‖/2 := by positivity
  obtain ⟨t,ht,hb⟩ := exists_between ((lt_div_iff₀' ha).mpr hr)
  have he := (lt_div_iff₀' ha).mp hb
  exact ⟨t,ht,he,physical_decrease hm hg h hs ht he.le⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
