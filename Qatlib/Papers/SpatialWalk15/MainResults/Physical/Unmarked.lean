/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SeparatedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact uniform state on the unmarked vertices

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Delete the marked coordinate from the normalized initial state. -/
def removed (i : V) := initial V - (ρ (Fintype.card V):ℂ) • ket i

/-- The normalized equal superposition over all remaining vertices. -/
def unmarked (i : V) := direction (removed i)

/-- Precisely the marked coordinate has been removed. -/
theorem removed_at (i j : V) :
    removed i j = if j = i then 0 else (ρ (Fintype.card V):ℂ) := by
  rw [removed,PiLp.sub_apply,PiLp.smul_apply,initial_at,ket_at,smul_eq_mul]
  split <;> ring

/-- The distance to the initial state before renormalization. -/
theorem deletion (i : V) : ‖removed i - initial V‖ = ρ (Fintype.card V) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [removed,sub_right_comm,sub_self,zero_sub,norm_neg,scale_norm,ket_norm,mul_one,
    abs_of_pos (rho_pos hn)]

/-- Nonzero mass on the unmarked set for the search regime. -/
theorem removed_pos (i : V) (h : ρ (Fintype.card V) < 1) : 0 < ‖removed i‖ := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have he := abs_norm_sub_norm_le (removed i) (initial V)
  rw [initial_norm hn,deletion,abs_le] at he
  linarith

/-- Exact normalization of the state in equation (3). -/
theorem unmarked_unit (i : V) (h : ρ (Fintype.card V) < 1) : ‖unmarked i‖ = 1 := by
  rw [unmarked,direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (removed_pos i h).ne']

/-- The two directions used in equation (3) are orthogonal. -/
theorem unmarked_off (i : V) : ⟪ket i,unmarked i⟫_ℂ = 0 := by
  rw [unmarked,direction,inner_smul_right,read_ket,removed_at,ite_eq_left rfl,mul_zero]

/-- Every unmarked vertex has the same coordinate. -/
theorem unmarked_at (i j : V) :
    unmarked i j = if j = i then 0 else
      (‖removed i‖:ℂ)⁻¹ * (ρ (Fintype.card V):ℂ) := by
  rw [unmarked,direction,PiLp.smul_apply,smul_eq_mul,removed_at,mul_ite,mul_zero]

/-- Replacing s by the unmarked state costs at most two initial amplitudes. -/
theorem unmarked_close (i : V) (h : ρ (Fintype.card V) < 1) :
    ‖unmarked i - initial V‖ ≤ 2*ρ (Fintype.card V) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have he := abs_norm_sub_norm_le (initial V) (removed i)
  rw [initial_norm hn,norm_sub_rev,deletion] at he
  have hm : (‖removed i‖:ℂ) • unmarked i = removed i := by
    rw [unmarked,direction,← mul_smul,mul_inv_cancel₀ (by exact_mod_cast (removed_pos i h).ne'),
      one_smul]
  have hu : ‖unmarked i - removed i‖ ≤ ρ (Fintype.card V) := by
    have hp : unmarked i - removed i = ((1-‖removed i‖:ℝ):ℂ) • unmarked i := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,hm]
    rwa [hp,scale_norm,unmarked_unit i h,mul_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (removed i) _).trans ?_
  rw [deletion]
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
