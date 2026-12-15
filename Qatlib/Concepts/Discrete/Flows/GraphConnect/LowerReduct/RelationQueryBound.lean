/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryPhaseOracle

@[expose] public section

/-!
# Operator norm and query bounds from finite relations

The adjacency matrix of a finite symmetric relation is a Hermitian adversary
witness. A constant row sum gives a lower bound on its Euclidean operator
norm, and products of changed-coordinate degrees bound the filtered operator
norms. The resulting circuit lower bound uses the finite-alphabet phase
oracle with a binary POVM.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.GraphConnect.LowerReduct

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality

noncomputable section

/-- The complex adjacency matrix of a finite relation represented by its neighbour sets. -/
def relationMatrix {X : Type} [DecidableEq X] (neighbors : X → Finset X) :
    Matrix X X ℂ := fun x y => if y ∈ neighbors x then 1 else 0

/-- On a nonempty finite domain, the constant vector witnesses an operator norm of at least the
common relation degree. -/
theorem degree_le_relation_norm {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (neighbors : X → Finset X) (d : ℕ) (hdegree : ∀ x, (neighbors x).card = d) :
    (d : ℝ) ≤ ‖relationMatrix neighbors‖ := by
  let v : EuclideanSpace ℂ X := WithLp.toLp 2 (fun _ => 1)
  have hv : v ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty X›
    have he := congrArg (fun w : EuclideanSpace ℂ X => w x) h
    simp [v] at he
  have he : (EuclideanSpace.equiv X ℂ).symm (relationMatrix neighbors *ᵥ WithLp.ofLp v) =
      (d : ℂ) • v := by
    ext x
    change (∑ y, (if y ∈ neighbors x then (1 : ℂ) else 0) * 1) = (d : ℂ) * 1
    simp only [mul_one]
    rw [← Finset.sum_filter]
    simp [hdegree]
  have h := Matrix.l2_opNorm_mulVec (relationMatrix neighbors) v
  rw [he, norm_smul, Complex.norm_natCast] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp h

/-- A symmetric zero-one matrix has Euclidean operator norm at most `sqrt L` if every
incident pair has degree product at most `L`. Isolated indices are allowed. -/
theorem relation_norm_le_sqrt_load {X : Type} [Fintype X] [DecidableEq X]
    (neighbors : X → Finset X) (L : ℕ)
    (hsymm : ∀ x y, y ∈ neighbors x ↔ x ∈ neighbors y)
    (hload : ∀ x y, y ∈ neighbors x → (neighbors x).card * (neighbors y).card ≤ L) :
    ‖relationMatrix neighbors‖ ≤ Real.sqrt L := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  let w : X → ℝ := fun y => ‖v y‖ ^ 2
  have hrow (x : X) :
      ‖(Matrix.toEuclideanLin (relationMatrix neighbors) v) x‖ ^ 2 ≤
        (neighbors x).card * ∑ y ∈ neighbors x, w y := by
    change ‖∑ y, (if y ∈ neighbors x then (1 : ℂ) else 0) * v y‖ ^ 2 ≤ _
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa [w] using
        (Finset.sum_mul_sq_le_sq_mul_sq (neighbors x) (fun _ => (1 : ℝ)) (fun y => ‖v y‖)))
  calc
    _ ≤ ∑ x, (neighbors x).card * ∑ y ∈ neighbors x, w y :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = ∑ y, (∑ x ∈ neighbors y, ((neighbors x).card : ℝ)) * w y := by
      have hconv : ∀ (z : X) (F : X → ℝ), ∑ y ∈ neighbors z, F y =
          ∑ y, if y ∈ neighbors z then F y else 0 := fun z F => by
        conv_lhs => rw [show neighbors z = Finset.univ.filter (fun y => y ∈ neighbors z) by
          ext y; simp]
        rw [Finset.sum_filter]
      calc ∑ x, ((neighbors x).card : ℝ) * ∑ y ∈ neighbors x, w y
          = ∑ x, ∑ y, if y ∈ neighbors x then ((neighbors x).card : ℝ) * w y else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, hconv x _]
        _ = ∑ y, ∑ x, if y ∈ neighbors x then ((neighbors x).card : ℝ) * w y else 0 :=
        Finset.sum_comm
        _ = ∑ y, (∑ x ∈ neighbors y, ((neighbors x).card : ℝ)) * w y :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_mul, hconv y _]
          exact Finset.sum_congr rfl fun x _ => by
            by_cases h : y ∈ neighbors x
            · rw [ite_eq_left h, ite_eq_left ((hsymm x y).1 h)]
            · rw [ite_eq_right h, ite_eq_right (fun hx => h ((hsymm x y).2 hx))]
    _ ≤ ∑ y, (L : ℝ) * w y := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hy : (neighbors y).card = 0
      · simp [Finset.card_eq_zero.mp hy]
      · have hy' : (0 : ℝ) < (neighbors y).card := by exact_mod_cast Nat.pos_of_ne_zero hy
        calc
          _ ≤ ∑ _x ∈ neighbors y, (L : ℝ) / (neighbors y).card := by
            refine Finset.sum_le_sum fun x hx => (le_div_iff₀ hy').2 ?_
            exact_mod_cast hload x y ((hsymm x y).2 hx)
          _ = L := by
            simp [ne_of_gt hy', mul_div_cancel₀]
    _ = _ := by rw [Finset.mul_sum]

/-- Finite-alphabet circuits distinguishing the Boolean labels of a regular symmetric
relation obey the refined positive adversary bound with changed-entry loads. -/
theorem relation_phase_query_bound {X W : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype W] {n q : ℕ} [NeZero q]
    (input : X → Fin n → Fin q) (answer : X → Bool)
    (neighbors : X → Finset X) (d L : ℕ)
    (hdegree : ∀ x, (neighbors x).card = d)
    (hsymm : ∀ x y, y ∈ neighbors x ↔ x ∈ neighbors y)
    (hopposite : ∀ x y, y ∈ neighbors x → answer x ≠ answer y)
    (hload : ∀ x y i, y ∈ neighbors x → input x i ≠ input y i →
      ((neighbors x).filter fun z => input x i ≠ input z i).card *
      ((neighbors y).filter fun z => input y i ≠ input z i).card ≤ L)
    (C : Circuit ((Fin n × Fin q) × W)) (psi : QState ((Fin n × Fin q) × W))
    (out : Bool → Matrix ((Fin n × Fin q) × W) ((Fin n × Fin q) × W) ℂ)
    (hrun : IsBoundedErrorRun input answer C psi out (1 / 4)) :
    (d : ℝ) ≤ 16 * QueryCount C * Real.sqrt L := by
  have hHerm : (relationMatrix neighbors).IsHermitian := by
    ext x y
    simp [Matrix.conjTranspose_apply, relationMatrix, hsymm y x]
  have hzero (x y : X) (he : answer x = answer y) : relationMatrix neighbors x y = 0 :=
    ite_eq_right fun h => hopposite x y h he
  have hfilter : maxFilterNorm input (relationMatrix neighbors) ≤ Real.sqrt L := by
    unfold maxFilterNorm
    apply Real.iSup_le _ (Real.sqrt_nonneg _)
    intro i
    let N := fun x => (neighbors x).filter fun y => input x i ≠ input y i
    have he : genAdvFilter input (relationMatrix neighbors) i = relationMatrix N := by
      ext x y
      by_cases h : input x i = input y i <;> simp [genAdvFilter, relationMatrix, N, h]
    rw [he]
    apply relation_norm_le_sqrt_load N L
    · intro x y
      simp only [N, Finset.mem_filter, hsymm x y, ne_comm (a := input x i)]
    · intro x y hy
      exact hload x y i (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have h := phase_povm_binary_query_lower_bound q n X W Bool input answer
    (relationMatrix neighbors) C psi out (1 / 4) hHerm hzero hrun (by simp)
  have hs : Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) ≤ 7 / 16 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num
  calc
    (d : ℝ) ≤ ‖relationMatrix neighbors‖ := degree_le_relation_norm neighbors d hdegree
    _ ≤ 8 * ((1 - 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) *
        ‖relationMatrix neighbors‖) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (norm_nonneg (relationMatrix neighbors))]
    _ ≤ 16 * QueryCount C * Real.sqrt L := by
      calc
        _ ≤ 8 * (2 * QueryCount C * maxFilterNorm input (relationMatrix neighbors)) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
        _ ≤ _ := by
          linarith [mul_le_mul_of_nonneg_left hfilter
            (show (0 : ℝ) ≤ 16 * QueryCount C by positivity)]

end

end Qatlib.Concepts.GraphConnect.LowerReduct
