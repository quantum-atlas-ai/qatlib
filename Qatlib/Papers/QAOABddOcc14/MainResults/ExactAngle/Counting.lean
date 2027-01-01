/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Algorithm
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Registers
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite loop counts for the exact integer comparisons

The triangular products use precisely the index pairs in the coefficient
formula. A rectangular table stores all derivatives and partial sums.
For each frequency, one further square table covers the power recurrence
for each cleared term. The finite sign table and the matrix are fixed by D.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial Hermite

/-- Every coefficient product used when successively multiplying by
the kernel. The last index is an actual convolution pair. -/
abbrev Products (p w : ℕ) := Fin p × (Σ i : Fin w, ↥(Finset.antidiagonal i.val))

/-- There are at most w² coefficient pairs per multiplication. -/
theorem products_le (p w : ℕ) : Fintype.card (Products p w) ≤ p*w^2 := by
  unfold Products
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _ : Fin w, w := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_coe,Finset.Nat.card_antidiagonal]
      exact i.isLt
    _ = _ := by simp [sq]

/-- Number of positions in four finite arithmetic tables. They cover the
bounded prime scan, all polynomial products, the derivative recurrence
and the power recurrence at all frequencies respectively. -/
def positions (N U p w : ℕ) :=
  Fintype.card (TrialTable U) + Fintype.card (Products p w) +
    Fintype.card (Fin w × Fin w) + Fintype.card (Fin (N+1) × Fin w × Fin w)

/-- A uniform bound for the loop positions when the prime and the
coefficient width are only known by upper bounds. -/
theorem positions_le {N U p w W : ℕ} (hp : p ≤ U) (hw : w ≤ W) :
    positions N U p w ≤ (U+1)^3 + (U+N+2) * W^2 := by
  rw [positions,trial_count]
  have h : Fintype.card (Products p w) ≤ U*W^2 :=
    (products_le p w).trans (Nat.mul_le_mul hp (Nat.pow_le_pow_left hw _))
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h) le_rfl) le_rfl) ?_
  simp only [Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ (U+1)^3 + U*W^2 + W*W + (N+1)*(W*W) := by gcongr
    _ = _ := by ring

/-- Each test in the finite sign list admits this polynomial bound on
the number of loop positions. -/
def loopBudget {d : ℕ} (D K e : ℕ) (U : Coefficients d) : ℕ[X] :=
  let P := primeBudget D K e U
  let W := scaleBudget D K e U + 1
  (P + 1)^3 + (P + C (2*d) + 2) * W^2

/-- The bound uses the actual prime chosen from the transformed integer
coefficient mass, including the positive frequency shift. -/
theorem loop_count {d D m e : ℕ} (K : ℕ) (U : Coefficients d) (q : ℤ[X])
    (h : ∀ i ≤ d, (q.coeff i).natAbs ≤ budget D m ^ e) :
    let p := nextPrime (K + mass (weights (transform U q)))
    positions (2*d) (upper D K e U m) p (size (kernel (100*D) (2*d)) p + 1) ≤
      (loopBudget D K e U).eval m := by
  have hp := query_prime K U q h
  simp only [loopBudget,eval_add,eval_mul,eval_pow,eval_one,eval_C,eval_ofNat,
    primeBudget_eval,scaleBudget_eval]
  apply positions_le hp
  apply Nat.succ_le_succ
  unfold scale
  exact (Nat.mul_le_mul_right _ hp).trans (by unfold size; omega)

/-- At fixed D the whole list has one polynomial operation envelope.
The finite output table is shared across all instances. -/
theorem program_tables (D K : ℕ) (t : Finset Test) (U : Coefficients (cap t)) :
    ∃ e : ℕ, ∀ {n : ℕ} (A : E3Instance n), A.BoundedOccurrence D →
      (∑ i : ↥t,
        let q := instantiate (cells D A) i.val
        let p := nextPrime (K + mass (weights (transform U q)))
        positions (2*cap t) (upper D K e U A.numEquations) p
          (size (kernel (100*D) (2*cap t)) p + 1)) ≤
      (C t.card * loopBudget D K e U).eval A.numEquations := by
  obtain ⟨e,h⟩ := resources D K t U
  refine ⟨e,?_⟩
  intro n A hb
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    loop_count K U (instantiate (cells D A) i.val) (fun j hj => ((h A hb i).1 j hj).2))).trans
  simp

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
