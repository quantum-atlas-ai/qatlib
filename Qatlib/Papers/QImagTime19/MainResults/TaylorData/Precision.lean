/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Weighted
public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Part
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit local degree absorbs every signed coefficient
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

/-- The logarithm of an upper bound on the number of signed
subproblems, the stability charge, and the requested accuracy. -/
def bits (q k r l : ℕ) := depth q k r l + (q+l) + (3+5*(q+l)) + l

theorem positive (q k r l : ℕ) : 1 ≤ bits q k r l := by unfold bits; omega

theorem difference_error (hn : 0 < n) (hβ : |β| ≤ 1) (ht : |β/n| ≤ 1/2)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hK : ∀ i, ‖filterTable A (β/n) i - K i‖ ≤ |β/n|/2^b)
    (hb : 1 ≤ b) (ha : ∀ i, ‖a i‖ = 1) (hL : L ≤ n*m)
    (S : Finset (Fin N)) (hc : B.card ≤ h) :
    traceDist (ClusterData.difference S a (filterTable A (β/n)) L B).value
      (ClusterData.difference S a K L B).value ≤ 2^h * (2^(3+5*h) / 2^b) := by
  have hh := combined B.powerset (SupportSeries.sign B)
    (part S a (filterTable A (β/n)) L) (part S a K L)
    (fun _ _ => sign _ _) (fun T hT =>
      part_error hn hβ ht hA hK hb ha hL ((card_le_card (mem_powerset.mp hT)).trans hc) S)
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hc) (by positivity))

theorem truncation (hn : 0 < n) (hβ : |β| ≤ 1) (ht : |β/n| ≤ 1/2)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hK : ∀ i, ‖filterTable A (β/n) i - K i‖ ≤ |β/n|/2^b)
    (hb : 1 ≤ b) (ha : ∀ i, ‖a i‖ = 1) (hL : L ≤ n*m)
    (S : Finset (Fin N)) (q k r l : ℕ) (hd : b = bits q k r l) :
    traceDist (acquire S q k r l a (filterTable A (β/n)) L).value
      (acquire S q k r l a K L).value ≤ 1/2^l := by
  let R := clusters F S q k r l
  let Q := 2^(q+l) * (2^(3+5*(q+l)) / (2:ℝ)^b)
  have hh := combined R (fun _ => 1) (ClusterData.difference S a (filterTable A (β/n)) L)
    (ClusterData.difference S a K L) (fun _ _ => norm_one)
    (fun B hB => difference_error hn hβ ht hA hK hb ha hL S (SupportSearch.cluster_size hB))
  have hc : (R.card:ℝ) ≤ 2^depth q k r l := by
    exact_mod_cast SupportSearch.cluster_count F S q k r l
  refine hh.trans ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Q)).trans_eq ?_)
  unfold Q
  rw [←mul_div_assoc,←mul_div_assoc,←mul_assoc,←pow_add,←pow_add,hd,bits,pow_add (n:=l)]
  rw [←div_div,div_self (by positivity)]

end Qatlib.Papers.QImagTime19.MainResults.TaylorData
