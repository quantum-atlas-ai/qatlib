/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A diagonal labelling with separated subset sums and a linear first gap

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}


/-- The binary value of the active leaf set. -/
def value (x : Fin n → Bool) := ∑ i, if x i then (2:ℕ)^i.val else 0

/-- Removing the least significant bit. -/
theorem value_succ (x : Fin (n+1) → Bool) :
    value x = (if x 0 then 1 else 0) + 2*value (fun i : Fin n => x i.succ) := by
  simp only [value,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,pow_succ',
    Finset.mul_sum,mul_ite,mul_zero]

/-- A binary value is smaller than the place reserved for the cardinality. -/
theorem value_lt (x : Fin n → Bool) : value x < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_succ,pow_succ]
    have h := ih (fun i => x i.succ)
    split <;> omega

/-- Binary values distinguish all assignments, including equal-weight strings. -/
theorem value_injective (n : ℕ) : Function.Injective (value (n:=n)) := by
  induction n with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    rw [value_succ,value_succ] at h
    have he : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h ⊢ <;> omega
    have ht : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) := by
      apply ih
      rw [he] at h
      omega
    funext i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact congrFun ht i

/-- Each active leaf contributes the same high bit and its private low bit. -/
def index (x : Fin n → Bool) := ∑ i, if x i then 2^n+(2:ℕ)^i.val else 0

/-- The low n bits remain unchanged by the added cardinality. -/
theorem index_eq (x : Fin n → Bool) :
    index x = value x + 2^n * (Finset.univ.filter (fun i => x i)).card := by
  unfold index value
  rw [← Finset.sum_const_nat (s:=Finset.univ.filter fun i => x i)
    (f:=fun _ => 2^n) (fun _ _ => rfl) |>.trans (Nat.mul_comm _ _),
    Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split <;> omega

/-- The diagonal energies can therefore encode every computational label. -/
theorem index_injective (n : ℕ) : Function.Injective (index (n:=n)) := by
  intro x y h
  have hh := congrArg (fun z : ℕ => z % 2^n) h
  rw [index_eq,index_eq,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (value_lt x),Nat.mod_eq_of_lt (value_lt y)] at hh
  exact value_injective n hh

/-- The unique zero assignment and the upper bound for all indices. -/
theorem index_bounds (x : Fin n → Bool) :
    index x < 2^n * (n+1) ∧ (x ≠ (fun _ => false) → 2^n ≤ index x) := by
  rw [index_eq]
  have hu := value_lt x
  let S := Finset.univ.filter (fun i => x i)
  have hc : S.card ≤ n := by simpa using S.card_le_univ
  have hm := Nat.mul_le_mul_left (2^n) hc
  change value x + 2^n*S.card < _ ∧ (_ → _ ≤ value x + 2^n*S.card)
  constructor
  · rw [Nat.mul_succ]
    omega
  intro hx
  have hs : 0 < S.card := by
    apply Finset.card_pos.mpr
    by_contra! he
    exact hx (funext fun i => by
      by_cases h : x i = true
      · have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        simp [he] at this
      · exact Bool.eq_false_iff.mpr h)
  exact (Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_left _ _)

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
