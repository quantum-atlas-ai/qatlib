/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BinaryTurns
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.AngleWord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Budgeting binary rounding and finite-alphabet synthesis separately

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

open Real

/-- Inverse precision per output bit. -/
def scale (b : ℕ) := b * 2^b

/-- A common signed repetition table for all circuits of a given precision. -/
def Table (z : Fin b → ℤ) : Prop :=
  ∀ i, (z i).natAbs ≤ 9*(scale b)^2 ∧
    ‖turn (z i * alpha) - turn (place i)‖ ≤ 2*π/(scale b:ℝ)

/-- The table does not depend on the cost function or the sample number. -/
theorem table (hb : 0 < b) : ∃ z : Fin b → ℤ, Table z := by
  have hl : 1 ≤ (scale b:ℝ) := by
    exact_mod_cast (show 1 ≤ scale b from Nat.one_le_iff_ne_zero.mpr (by unfold scale; positivity))
  have h (i : Fin b) := fixed hl (place_mem i)
  choose z hz using h
  refine ⟨z,fun i => ⟨?_,(hz i).2⟩⟩
  have he : ((z i).natAbs:ℝ) = |(z i:ℝ)| := by
    cases z i with
    | ofNat k => simp
    | negSucc k =>
      simp
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 + -(k:ℝ) ≤ 0)]
      ring
  have hh := (hz i).1
  rw [← he] at hh
  exact_mod_cast hh

/-- Adding independent phase errors is valid in the ordinary complex norm.
No global phase is discarded. -/
theorem combine (u v a b : ℝ) :
    ‖turn (u+a) - turn (v+b)‖ ≤ ‖turn u - turn v‖ + ‖turn a - turn b‖ := by
  rw [turn_add,turn_add]
  have h := dist_triangle (turn u * turn a) (turn v * turn a) (turn v * turn b)
  simpa only [dist_eq_norm,← sub_mul,← mul_sub,norm_mul,turn_norm,mul_one,one_mul] using h

/-- A telescoping inequality over an arbitrary subset of output wires. -/
theorem sum_error {z : Fin b → ℤ} (hz : Table z) (y : Reg b) (S : Finset (Fin b)) :
    ‖turn (∑ i ∈ S, contribution z y i) - turn (∑ i ∈ S, if y i then place i else 0)‖ ≤
      S.card * (2*π/(scale b:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_succ,add_mul,one_mul,add_comm ((S.card:ℝ) * _)]
    refine (combine _ _ _ _).trans (add_le_add ?_ ih)
    cases hy : y i
    · simp only [contribution,hy,Bool.false_eq_true,↓reduceIte,sub_self,norm_zero]
      positivity
    · simpa only [contribution,hy,↓reduceIte] using (hz i).2

/-- Each phase entry incurs at most 2π/2ᵇ in synthesis and the same in rounding. -/
theorem phase_error {z : Fin b → ℤ} (hb : 0 < b) (hz : Table z)
    {y : Reg b} {x : ℝ} (ha : Accurate y x) :
    ‖output z y - turn x‖ ≤ 4*π/(2:ℝ)^b := by
  have h := sum_error hz y Finset.univ
  rw [← expand,Finset.card_univ,Fintype.card_fin,scale,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at h
  have hs : (b:ℝ)*(2*π/((b:ℝ)*2^b)) = 2*π/2^b := by field_simp
  rw [hs] at h
  have ht := dist_triangle (output z y) (turn (fraction y)) (turn x)
  simp only [dist_eq_norm] at ht
  exact ht.trans ((add_le_add h ha.chord).trans_eq (by ring))

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
