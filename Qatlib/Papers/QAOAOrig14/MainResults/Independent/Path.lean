/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Connected
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two affine intervals of the independent-set path

Equations (46) and (47) interpolate from −C to B to C. The
path uses the same legal strings and operators as the circuit.
Every legal move retains a positive weight in the open interval.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent

open Matrix
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) {T t : ℝ}

/-- The two parts of the Hamiltonian with physical time t and runtime T. -/
def path (T t : ℝ) : Matrix (Legal G) (Legal G) ℂ :=
  if t ≤ T/2 then (1 - 2*t/T) • (-driver G) + (2*t/T) • mixer G
  else (2 - 2*t/T) • mixer G + (2*t/T - 1) • driver G

/-- First interval, Eq. (46). -/
theorem equation46 (ht : t ≤ T/2) :
    path G T t = (1 - 2*t/T) • (-driver G) + (2*t/T) • mixer G :=
  ite_eq_left ht

private theorem midpoint_factor (hT : 0 < T) : 2*(T/2)/T = 1 := by
  field_simp

/-- Both affine expressions give B at the join. -/
theorem path_mid (hT : 0 < T) : path G T (T/2) = mixer G := by
  rw [equation46 G le_rfl,midpoint_factor hT]
  simp

/-- Second interval, Eq. (47), including the common midpoint. -/
theorem equation47 (hT : 0 < T) (ht : T/2 ≤ t) :
    path G T t = (2 - 2*t/T) • mixer G + (2*t/T - 1) • driver G := by
  rcases ht.eq_or_lt with rfl|hlt
  · rw [path_mid G hT,midpoint_factor hT]
    norm_num
  exact ite_eq_right (not_le.mpr hlt)

/-- The initial and final operators have the required signs. -/
theorem path_ends (hT : 0 < T) : path G T 0 = -driver G ∧ path G T T = driver G := by
  rw [equation46 G (by linarith only [hT] : (0:ℝ) ≤ T/2),
    equation47 G hT (by linarith only [hT] : T/2 ≤ T),mul_div_cancel_right₀ _ hT.ne']
  norm_num

/-- Both stages are Hermitian at every time. -/
theorem path_hermitian (T t : ℝ) : (path G T t)ᴴ = path G T t := by
  unfold path
  split <;> simp [conjTranspose_smul,driver_hermitian,mixer_hermitian]

/-- The path is continuous through the switch between the two stages. -/
theorem path_continuous (hT : 0 < T) : Continuous (path G T) := by
  unfold path
  refine continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop) ?_
  intro u hu
  change u = T/2 at hu
  rw [hu,midpoint_factor hT]
  norm_num

/-- Every off-diagonal entry is the weight of the legal move times
the walk coefficient of its interval. -/
theorem off_diagonal (T t : ℝ) {x y : Legal G} (hxy : x ≠ y) :
    path G T t x y =
      if (walkGraph G).Adj x y then
        (((if t ≤ T/2 then 2*t/T else 2 - 2*t/T : ℝ)) : ℂ)
      else 0 := by
  classical
  unfold path
  split <;> simp [walkGraph,mixer,driver,diagonal_apply_ne _ hxy,Complex.real_smul]

/-- A legal move has strictly positive weight at every interior time. -/
theorem positive_move (ht : 0 < t) (hu : t < T) {x y : Legal G}
    (h : (walkGraph G).Adj x y) : 0 < (path G T t x y).re := by
  have hT := ht.trans hu
  rw [off_diagonal G T t h.ne,ite_eq_left h,Complex.ofReal_re]
  split
  · exact div_pos (by linarith) hT
  · rw [sub_pos,div_lt_iff₀ hT]
    linarith only [hu]

end Qatlib.Papers.QAOAOrig14.MainResults.Independent
