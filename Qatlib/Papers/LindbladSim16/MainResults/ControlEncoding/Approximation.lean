/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Vector
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Loss
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Distance

@[expose] public section

/-!
# Control-state approximation before the original multiplexed gates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

theorem decoded_normalized (hz : R.coeff z.1 z.2 = 1) (r h : ℕ) :
    (∑ a : Fin r → J × A, ‖decoded R z h a‖^2) = 1 := by
  have hs := before_normalized (compressed R z r h) (vacant z.1 r h) (vacant z r h)
    (compressed_pos R z hz r h)
  change (∑ x, ‖loaded R z r h x‖^2) = 1 at hs
  rw [Fintype.sum_prod_type,Finset.sum_comm] at hs
  rw [← hs]
  let f := fun a : Fin r → J × A => ‖decoded R z h a‖^2
  have he : (∑ a, f a) = ∑ a : Small z r h, f a.val := by
    rw [sum_small]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : count z a ≤ h <;> simp [f,ha,decoded]
  rw [show (∑ a, ‖decoded R z h a‖^2) = ∑ a, f a from rfl,he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (address a)]
  · simp [f,decoded,a.property]
  · intro j _ hj
    rw [off_address R z j a hj]
    simp
  · simp

theorem compare (hz : R.coeff z.1 z.2 = 1) (h : ℕ) (a : Fin r → J × A) :
    (compressed R z r h).weight / R.weight^r * ‖decoded R z h a‖^2 ≤
      ‖beforeWord R z.1 z.2 a‖^2 := by
  unfold decoded
  split
  next ha =>
    rw [loaded,before_law,before_word_law]
    have hc := compressed_pos R z hz r h
    have hp := hc.trans_le (compressed_weight R z r h)
    rw [div_mul_div_comm,mul_comm (compressed R z r h).weight,
      mul_div_mul_right _ _ hc.ne']
    exact div_le_div_of_nonneg_right (dominated R z ⟨a,ha⟩) hp.le
  · simp

/-- The decoded result of the actual row preparations is within
twice the chosen amplitude tolerance of the full product state. -/
theorem approximation (hz : R.coeff z.1 z.2 = 1) (hw : 1 ≤ R.weight)
    (ht : tail z (law R) r h ≤ η^2) :
    (∑ a : Fin r → J × A, ‖beforeWord R z.1 z.2 a - decoded R z h a‖^2) ≤ (2*η)^2 := by
  have hp := zero_lt_one.trans_le hw
  have h1 := one_le_pow₀ hw (n:=r)
  have hc := compressed_pos R z hz r h
  have hh := compressed_weight R z r h
  have he : R.weight^r - (compressed R z r h).weight ≤ 2*η^2 :=
    (weight_loss R z r h).trans (mul_le_mul_of_nonneg_left ht zero_le_two)
  refine (distance _ _ (div_nonneg hc.le (pow_nonneg hp.le _))
    ((div_le_one (pow_pos hp _)).mpr hh)
    (product_real R z) (decoded_real R z h)
    (product_normalized R z hp r) (decoded_normalized R z hz r h)
    (compare R z hz h)).trans ?_
  rw [← div_self (pow_pos hp r).ne',← sub_div]
  have ha := (div_le_self (sub_nonneg.mpr hh) h1).trans he
  linarith only [ha]

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
