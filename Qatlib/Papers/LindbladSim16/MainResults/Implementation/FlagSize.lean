/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized time changes by at most two after raising all norms

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}


namespace Padding

/-- Padding increases the scaled size by at most one per supplied matrix. -/
theorem cost (hD : 0 < D) (S : Spec D m) (hu : 0 ≤ u) :
    u * S.size ≤ (raised S u).size ∧ (raised S u).size ≤ u * S.size + (m + 1) := by
  rw [size hD S hu,S.size_eq,Euler.Spec.rate,mul_add,Finset.mul_sum]
  refine ⟨add_le_add (le_max_left _ _) (Finset.sum_le_sum fun _ _ => le_max_left _ _),?_⟩
  have hm (a : ℝ) (h : 0 ≤ a) : max a 1 ≤ a + 1 :=
    max_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left h)
  refine (add_le_add (hm (u * ‖S.ham‖) (by positivity))
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      hm (u * ‖S.jump i‖^2) (by positivity))).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Use any known positive scale bound, even when the true size vanishes. -/
def multiplier (m : ℕ) (B : ℝ) : ℝ := (m + 1) / B

/-- The multiplier is computable from a single scale and the list length. -/
theorem multiplier_pos (m : ℕ) {B : ℝ} (hb : 0 < B) : 0 < multiplier m B := by
  unfold multiplier
  positivity

/-- The entire enlarged instance has a known size bound independent of its entries. -/
theorem bounded (hD : 0 < D) {B : ℝ} (hb : 0 < B) {S : Spec D m} (hs : S.size ≤ B) :
    (raised S (multiplier m B)).size ≤ 2 * (m+1) := by
  have hu := multiplier_pos m hb
  refine (cost hD S hu.le).2.trans ?_
  have hl := mul_le_mul_of_nonneg_left hs hu.le
  rw [multiplier,div_mul_cancel₀ _ hb.ne'] at hl
  change (m + 1 : ℝ) / B * S.size + (m+1) ≤ _
  linarith only [hl]

/-- The same clock reduction works for every instance of size at most B. -/
theorem clock (hD : 0 < D) {B : ℝ} (hb : 0 < B) {S : Spec D m} (hs : S.size ≤ B)
    (ht : 0 ≤ t) :
    let u := multiplier m B
    t * S.size ≤ t / u * (raised S u).size ∧ t / u * (raised S u).size ≤ 2 * (t * B) := by
  have hu := multiplier_pos m hb
  dsimp only
  constructor
  · have h := (cost hD S hu.le).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg ht hu.le))
    rw [← mul_assoc,div_mul_cancel₀ _ hu.ne']
  · refine (mul_le_mul_of_nonneg_left (bounded hD hb hs) (div_nonneg ht hu.le)).trans_eq ?_
    rw [multiplier]
    field_simp

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
