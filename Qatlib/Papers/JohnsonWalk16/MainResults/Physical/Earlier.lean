/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Background
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Endpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The complete and triangular graphs cited in Section 1

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Background

variable {n k : ℕ} {w : JohnsonVertex n k} {γ : ℝ}

/-- In the complete graph the partner is the marked ket itself. -/
theorem complete_partner (hn : 2 ≤ n) (w : JohnsonVertex n 1) :
    solves w (1/(n:ℝ)) (fun i => if i = 0 then 1 else 0) := by
  refine ⟨rfl,fun v => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [row hn,valency,rho_sq,Nat.choose_one_right]
  simp only [← zero_iff]
  have hd : exchangeDistance v w ≤ 1 := distance_le _ _
  generalize exchangeDistance v w = i at hd ⊢
  interval_cases i <;> norm_num
  field_simp

/-- Exact transfer in the first Johnson family. -/
theorem complete_search (hn : 2 ≤ n) (w : JohnsonVertex n 1) :
    hit w (1/(n:ℝ)) (Real.pi/2*Real.sqrt n) = 1 := by
  have h := guarantee hn (complete_partner hn w)
  have e : profile w (fun i => if i = 0 then 1 else 0) = ket w := by
    ext v
    rw [ket_at]
    by_cases he : v = w <;> simp [profile,zero_iff,he]
  rw [e,sub_self,norm_zero,duration,Nat.choose_one_right] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))

/-- A rate for the triangular case fixed by a solution with zero
outer-shell amplitude. -/
def triangular_rate (n : ℕ) := ((n:ℝ)+2)/(4*(n.choose 2:ℝ))

/-- The first off-mark shell has a small amplitude and the outer shell vanishes. -/
def wedge (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1/((n:ℝ)+2)
  | _ => 0

/-- The triangular profile satisfies both the mark equation and all
off-mark equations on the original graph. -/
theorem triangular_partner (hn : 4 ≤ n) (w : JohnsonVertex n 2) :
    solves w (triangular_rate n) (wedge n) := by
  refine ⟨rfl,fun v => ?_⟩
  have hp : 0 < (n.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN := two_count (n := n) (by omega)
  rw [row hn,valency,rho_sq,triangular_rate]
  simp only [← zero_iff]
  have hd : exchangeDistance v w ≤ 2 := distance_le _ _
  generalize exchangeDistance v w = i at hd ⊢
  interval_cases i <;> norm_num [wedge] <;> field_simp <;> first | ring1 | linarith only [hN]

/-- The correction comes entirely from the first distance shell. -/
theorem wedge_size (hn : 4 ≤ n) (w : JohnsonVertex n 2) :
    ‖profile w (wedge n) - ket w‖^2 ≤ 2/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (shellCount w 1:ℝ) = 2*((n:ℝ)-2) := by
    rw [shellCount_eq_choose w 1 (by decide),Nat.choose_one_right,Nat.choose_one_right,
      Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  rw [remove_mark,profile_norm,Fin.sum_univ_three]
  norm_num [wedge,h1]
  field_simp
  nlinarith

/-- Quantitative quadratic speedup in the number of vertices of the
triangular graph, recorded separately as background. -/
theorem triangular_search (hn : 4 ≤ n) (w : JohnsonVertex n 2) :
    |hit w (triangular_rate n) (Real.pi/2*Real.sqrt (n.choose 2)) - 1| ≤
      (Real.pi+1)^2 * (2/(n:ℝ)) :=
  (guarantee hn (triangular_partner hn w)).trans
    (mul_le_mul_of_nonneg_left (wedge_size hn w) (sq_nonneg _))

end Background

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
