/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.LieDisplay
public import Qatlib.Papers.RepeatedLind23.MainResults.ProductChecks

@[expose] public section

/-!
# A complete charge bound using the commutator expression in Eq. (63)

The additive term covers at least one segment per occurrence. The same
actual words and bath preparations satisfy the total accuracy guarantee.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {D L m : ℕ}

/-- Cost of the first-order words after paying the error at every label. -/
theorem lie_charge {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    {H : Fin L → Operator D} (hh : ∀ j, (H j).IsHermitian) (hH : ∑ j, H j = G.ham)
    (hm : 0 < m) (h : Thermal.Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let n := count hm G V ω t ε
    let τ := t / n
    let K := terms H V ω τ
    let r := fun i => segments (K i) τ (tolerance m n ε)
    let f := fun i => firstDisplay (couplingCost H (V i)) (bathCost (V i) (ω i))
      (fullPairs H) t ε n m
    Executes G (fun i => lie (K i) τ (r i)) p n t ε ∧
    (charge n (fun i => (lieWord (K i) τ (r i)).length) : ℝ) ≤
      ((L:ℝ) + 2) * m * (n + 8 * Thermal.peak hm f) := by
  intro n τ K r f
  obtain ⟨ha,hq,_⟩ := lie_run hh hH hm h hp ω ht he
  have hn : 0 < n := (Execution.schedule hm h hp ω ht he).1
  have hb (i : Fin m) : n * (r i : ℝ) ≤ n + 8 * Thermal.peak hm f :=
    (rounded_label hm hn H (V i) (ω i) ht he).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Thermal.le_peak hm f i) (by norm_num)) _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  refine ⟨ha,?_⟩
  have hq' : charge n (fun i => (lieWord (K i) τ (r i)).length) =
      n * (L+2) * ∑ i, r i := hq
  rw [hq']
  push_cast
  rw [mul_comm (n : ℝ),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- On the free clock, even the printed normalization yields a zero maximum. -/
theorem zero_display (m : ℕ) (t ε ν : ℝ) :
    let H := fun _ : Fin 1 => pauliZ
    firstDisplay (couplingCost H 0) (bathCost (0 : Operator 2) 0) (fullPairs H) t ε ν m = 0 := by
  have h : Thermal.interaction (0 : Operator 2) = 0 := by
    ext i j
    simp [Thermal.interaction]
  simp [firstDisplay,couplingCost,bathCost,fullPairs,h,pfComm]

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
