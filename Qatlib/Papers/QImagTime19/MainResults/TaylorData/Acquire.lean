/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Precision
public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Readout accuracy from only the product input and the local coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorData

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters depth)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (mask sites part acquire)
open Qatlib.Papers.QImagTime19.MainResults.PolynomialPath (path selected Regular)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition transitions)

variable {N m n k r q l L b h : ℕ} {S T : Finset (Fin N)} {B : Finset (Fin m)}
    {F : Fin m → Finset (Fin N)} {A K : Filters F} {a : Fin N → State Bool} {β τ δ : ℝ}

variable [NeZero m]
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state recovery)

omit [NeZero m] in
theorem beta (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1) : |β| ≤ 1 := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hv : (1:ℝ) ≤ 192*k*r :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) h₂
  exact (le_mul_of_one_le_left (abs_nonneg _) hv).trans ht

omit [NeZero m] in
theorem block_error (ht : |τ| ≤ 1/2) (hA : ∀ i, ‖A i‖ ≤ 1) (q k r l : ℕ) (i : Fin m) :
    ‖filterTable A τ i - (FilterTaylor.table A τ (bits q k r l)).value i‖ ≤ 1 / 2^l := by
  refine (FilterTaylor.table_error hA ht _ _).trans ?_
  have hu : |τ| ≤ 1 := ht.trans (by norm_num)
  have hh : l ≤ bits q k r l := Nat.le_add_left _ _
  gcongr
  norm_num

/-- The two independent truncations are Boolean support size and
polynomial order. Both are controlled before invoking the pulse solver. -/
theorem accuracy (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (hL : L ≤ n*m) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hq : S.card ≤ q) (l : ℕ) :
    let K := (FilterTaylor.table A (β/n) (bits q k r l)).value
    let out := acquire S q k r l a K L
    traceDist out.value (marginal S (trotterSeq (embedded A) (β/n) (tensor a) L)) ≤ 2/2^l := by
  intro K out
  let b := bits q k r l
  have ht' := WindowProgram.time_step hn hk hr ht
  have hh := ClusterData.accuracy hn hk hr ht hF hL he hf hA ha hq l
  have hu := truncation hn (beta hk hr ht) ht' hA (FilterTaylor.table_error hA ht' b)
    (positive q k r l) ha hL S q k r l rfl
  rw [WindowWork.reverse] at hu
  refine (triangle _ _ _).trans ((add_le_add hu hh.2.2.2).trans_eq ?_)
  rw [←add_div,one_add_one_eq_two]

end Qatlib.Papers.QImagTime19.MainResults.TaylorData
