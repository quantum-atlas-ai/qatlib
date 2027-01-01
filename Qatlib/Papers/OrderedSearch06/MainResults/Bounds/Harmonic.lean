/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Progress
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Initial overlap and the harmonic-number lower bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

open General

/-- The total reciprocal weight of pairs ending at input j. -/
theorem row_sum (j : Fin n) :
    (∑ i : Fin n, if i < j then 1 / (j.val-(i.val:ℝ)) else 0) = (harmonic j.val : ℝ) := by
  rw [← sum_filter,harmonic]
  push_cast
  refine sum_bij' (fun i _ => j.val-1-i.val)
    (fun d _ => (⟨j.val-1-d,by omega⟩ : Fin n)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,Fin.lt_def] at hi
    exact mem_range.mpr (by omega)
  · intro d hd
    have := mem_range.mp hd
    exact mem_filter.mpr ⟨mem_univ _,Fin.lt_def.mpr (by dsimp;omega)⟩
  · intro i hi
    have := Fin.lt_def.mp (mem_filter.mp hi).2
    exact Fin.ext (by dsimp;omega)
  · intro d hd
    have := mem_range.mp hd
    dsimp
    omega
  · intro i hi
    have h := Fin.lt_def.mp (mem_filter.mp hi).2
    rw [one_div,Nat.cast_sub (by omega : i.val ≤ j.val-1),Nat.cast_sub (by omega : 1 ≤ j.val)]
    push_cast
    ring

/-- Summing all pair weights counts each distance with its exact multiplicity. -/
theorem total_weight (n : ℕ) :
    ∑ j ∈ range n, (harmonic j : ℝ) = n * ((harmonic n : ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,harmonic_succ]
    push_cast
    field_simp
    ring

variable [Fintype ι]

/-- All pairwise overlaps of a common normalized input are one. -/
theorem start_value (n : ℕ) {ψ : QState ι} (hp : Normalized ψ) :
    progress (fun _ : Fin n => ψ) = n * ((harmonic n : ℝ)-1) := by
  rw [progress,sum_comm]
  simp only [(normalized_iff_inner_self _).mp hp,Complex.one_re,row_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => (harmonic j : ℝ)),total_weight]

variable [DecidableEq ι] [NeZero n]

/-- A comparison word with orthogonal outputs uses at least
(H_n−1)/π queries. This supports the cited lower bound in the introduction. -/
theorem harmonic_bound (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {C : Circuit ι} (hu : IsUnitaryCircuit C) {ψ : QState ι} (hp : Normalized ψ)
    (he : Exact (fun j => Run (oracle a s j) C ψ)) :
    ((harmonic n : ℝ)-1) / π ≤ QueryCount C := by
  have ht := word a hs hu (fun _ => ψ) (fun _ => hp)
  rw [start_value n hp,final_value he,sub_zero] at ht
  rw [div_le_iff₀ Real.pi_pos]
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)).mp
  linarith only [ht]

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
