/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AADistrib26.MainResults.DecisionTreeDerandomization
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Derandomization for independent bit and response pairs

[GirishMittalNehoranRaz2026], Lemma 2.3. Construct the conditional answer
table from the joint law, then derandomize with the public decision-tree result.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AADistrib26

namespace Qatlib.Papers.AADistrib26

/-- The probability of the specified bit under a joint bit and response law. -/
def bitMass {α : Type} [Fintype α] (p : FinDist (Bool × α)) (b : Bool) : ℝ :=
  ∑ z : α, p.prob (b, z)

/-- The response law conditioned on a bit, with a fixed default response when
the conditioning bit has probability zero. -/
noncomputable def bitResponseLaw {α : Type} [Fintype α] [DecidableEq α]
    (default : α) (p : FinDist (Bool × α)) (b : Bool) : FinDist α where
  prob z := if bitMass p b = 0 then if z = default then 1 else 0 else
    p.prob (b, z) / bitMass p b
  nonneg z := by
    split
    · split <;> norm_num
    · exact div_nonneg (p.nonneg _) (Finset.sum_nonneg fun z _ => p.nonneg (b, z))
  sum_one := by
    by_cases h : bitMass p b = 0
    · simp [h]
    · simp only [h, ite_false, ← Finset.sum_div]
      exact div_self h

/-- Multiplying the conditional response mass by the bit mass recovers the
joint law, including bits of zero probability. -/
theorem bit_mass_mul_response {α : Type} [Fintype α] [DecidableEq α]
    (default : α) (p : FinDist (Bool × α)) (b : Bool) (z : α) :
    bitMass p b * (bitResponseLaw default p b).prob z = p.prob (b, z) := by
  by_cases h : bitMass p b = 0
  · have hle : p.prob (b, z) ≤ bitMass p b :=
      Finset.single_le_sum (f := fun x => p.prob (b, x)) (fun x _ => p.nonneg (b, x))
        (Finset.mem_univ z)
    rw [h] at hle ⊢
    rw [zero_mul, le_antisymm hle (p.nonneg (b, z))]
  · simp only [bitResponseLaw, h, ite_false]
    rw [mul_comm, div_mul_cancel₀ _ h]

open Finset in
/-- Independent coordinate laws give a probability law on records. -/
noncomputable def coordinateProduct {n : ℕ} {α : Type} [Fintype α]
    (p : Fin n → FinDist α) : FinDist (Fin n → α) := by
  classical
  refine ⟨fun xs => ∏ i, (p i).prob (xs i), ?_, ?_⟩
  · exact fun xs => prod_nonneg fun i _ => (p i).nonneg (xs i)
  · change (∑ xs ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset α)),
       ∏ i, (p i).prob (xs i)) = 1
    rw [sum_prod_piFinset]
    simp only [FinDist.sum_one, prod_const_one]

/-- A table segment stores responses for both possible values of the input bit. -/
def selectResponse {α : Type} (b : Bool) (r : α × α) : α :=
  if b then r.2 else r.1

/-- The two entries in one table segment are sampled independently. -/
noncomputable def pairedResponses {α : Type} [Fintype α] [DecidableEq α]
    (default : α) (p : FinDist (Bool × α)) : FinDist (α × α) :=
  (bitResponseLaw default p false).independentPair (bitResponseLaw default p true)

open Finset in
/-- Selecting a table entry at a specified bit gives its conditional probability mass. -/
theorem paired_response_select {α : Type} [Fintype α] [DecidableEq α]
    (default : α) (p : FinDist (Bool × α)) (b : Bool) (z : α) :
    (∑ r, (pairedResponses default p).prob r * (if selectResponse b r = z then 1 else 0)) =
      (bitResponseLaw default p b).prob z := by
  cases b
  · calc
      _ = ∑ x : α, ∑ y : α, (pairedResponses default p).prob (x,y) *
          (if x = z then 1 else 0) :=
        Fintype.sum_prod_type' (fun x y : α =>
          (pairedResponses default p).prob (x,y) * (if x = z then 1 else 0))
      _ = ∑ x : α, if x = z then ∑ y : α, (pairedResponses default p).prob (x,y) else 0 := by
        apply sum_congr rfl
        intro x hx
        split <;> simp [*]
      _ = _ := by simp [pairedResponses, FinDist.independentPair_sum_left]
  · calc
      _ = ∑ x : α, ∑ y : α, (pairedResponses default p).prob (x,y) *
          (if y = z then 1 else 0) :=
        Fintype.sum_prod_type' (fun x y : α =>
          (pairedResponses default p).prob (x,y) * (if y = z then 1 else 0))
      _ = ∑ y : α, ∑ x : α, (pairedResponses default p).prob (x,y) *
          (if y = z then 1 else 0) := sum_comm
      _ = ∑ y : α, if y = z then ∑ x : α, (pairedResponses default p).prob (x,y) else 0 := by
        apply sum_congr rfl
        intro y hy
        split <;> simp [*]
      _ = _ := by simp [pairedResponses, FinDist.independentPair_sum_right]

open Finset in
/-- The independent answer table and the original input marginal reproduce
the full joint probability of every input and response pair. -/
theorem conditional_table_joint_mass {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (default : α) (p : Fin n → FinDist (Bool × α)) (x : Fin n → Bool) (z : Fin n → α) :
    let seed := coordinateProduct (fun i => pairedResponses default (p i))
    (∏ i, bitMass (p i) (x i)) *
      (∑ r, seed.prob r * (if (fun i => selectResponse (x i) (r i)) = z then 1 else 0)) =
      ∏ i, (p i).prob (x i, z i) := by
  classical
  dsimp only
  have hInd (r : Fin n → α × α) :
      (if (fun i => selectResponse (x i) (r i)) = z then (1 : ℝ) else 0) =
        ∏ i, (if selectResponse (x i) (r i) = z i then (1 : ℝ) else 0) := by
    split
    · rename_i h
      simp [congrFun h]
    · rename_i h
      have hsome : ∃ i, selectResponse (x i) (r i) ≠ z i := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨i, hi⟩ := hsome
      symm
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp_rw [hInd]
  change (∏ i, bitMass (p i) (x i)) *
    (∑ r : Fin n → α × α, (∏ i, (pairedResponses default (p i)).prob (r i)) *
       ∏ i, (if selectResponse (x i) (r i) = z i then (1 : ℝ) else 0)) = _
  simp_rw [← prod_mul_distrib]
  have hlaw :
      (∑ r : Fin n → α × α,
        ∏ i, (pairedResponses default (p i)).prob (r i) *
          (if selectResponse (x i) (r i) = z i then (1 : ℝ) else 0)) =
        ∏ i, (bitResponseLaw default (p i) (x i)).prob (z i) := by
    change (∑ r ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset (α × α))),
       ∏ i, (pairedResponses default (p i)).prob (r i) *
         (if selectResponse (x i) (r i) = z i then (1 : ℝ) else 0)) = _
    rw [sum_prod_piFinset (univ : Finset (α × α))
      (fun i r => (pairedResponses default (p i)).prob r *
        (if selectResponse (x i) r = z i then (1 : ℝ) else 0))]
    simp_rw [paired_response_select]
  rw [hlaw, ← prod_mul_distrib]
  simp_rw [bit_mass_mul_response]

open Finset in
/-- Summing a finite expectation by the output fibers of an observation. -/
private theorem sum_over_observation {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (mass : Ω → ℝ) (observe : Ω → Y) (f : Y → ℝ) :
    (∑ r, mass r * f (observe r)) =
      ∑ y, (∑ r, mass r * (if observe r = y then (1 : ℝ) else 0)) * f y := by
  symm
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← mul_sum]
  congr 1
  simp [ite_mul]

open Finset in
/-- The sampled answer table reproduces the joint mean of any loss function
under the original mutually independent bit-and-response pairs. -/
theorem conditional_table_joint_expectation {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (default : α) (p : Fin n → FinDist (Bool × α))
    (loss : (Fin n → Bool) → (Fin n → α) → ℝ) :
    let seed := coordinateProduct (fun i => pairedResponses default (p i))
    (∑ x : Fin n → Bool, (∏ i, bitMass (p i) (x i)) *
      ∑ r, seed.prob r * loss x (fun i => selectResponse (x i) (r i))) =
      ∑ x : Fin n → Bool, ∑ z : Fin n → α, (∏ i, (p i).prob (x i, z i)) * loss x z := by
  dsimp only
  apply sum_congr rfl
  intro x hx
  rw [sum_over_observation
    (fun r : Fin n → α × α => (coordinateProduct fun i => pairedResponses default (p i)).prob r)
    (fun r i => selectResponse (x i) (r i)) (loss x), mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [← mul_assoc]
  congr 1
  exact conditional_table_joint_mass default p x z

open Finset

/-- The marginal law of the input bit, obtained by summing over its paired response. -/
def marginalBit {α : Type} [Fintype α] (p : FinDist (Bool × α)) : FinDist Bool where
  prob := bitMass p
  nonneg b := sum_nonneg fun z _ => p.nonneg (b, z)
  sum_one := (Fintype.sum_prod_type' (fun b z => p.prob (b, z))).symm.trans p.sum_one

/-- The row-major bit input represented by a record of response blocks. -/
def flattenBlocks {n m : ℕ} (z : Fin n → Fin m → Bool) : Fin (n * m) → Bool :=
  fun j => z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- Reinterpret a bit query as a query to its containing block, followed by
a local lookup of the original bit. -/
def ResponseTree.readBlocks {n m : ℕ} :
    ResponseTree (n * m) Bool → ResponseTree n (Fin m → Bool)
  | .leaf value => .leaf value
  | .query j branch =>
    let ij := finProdFinEquiv.symm j
    .query ij.1 fun response => ResponseTree.readBlocks (branch (response ij.2))

/-- Block reinterpretation gives the original tree's value on every flattened record. -/
theorem ResponseTree.eval_readBlocks {n m : ℕ} (tree : ResponseTree (n * m) Bool)
    (z : Fin n → Fin m → Bool) : (ResponseTree.readBlocks tree).eval z = tree.eval (flattenBlocks z) := by
  induction tree with
  | leaf => rfl
  | query j branch ih => exact ih (flattenBlocks z j)

/-- A simulated bit query consumes at most one block query, including repeated queries. -/
theorem ResponseTree.depth_readBlocks_le {n m : ℕ} (tree : ResponseTree (n * m) Bool) :
    (ResponseTree.readBlocks tree).depth ≤ tree.depth := by
  induction tree with
  | leaf => rfl
  | query j branch ih =>
    unfold ResponseTree.readBlocks ResponseTree.depth
    apply Nat.add_le_add_left
    exact Finset.sup_le fun (response : Fin m → Bool) _ =>
      (ih (response (finProdFinEquiv.symm j).2)).trans
        (Finset.le_sup (f := fun b => (branch b).depth) (Finset.mem_univ _))

/-- [GirishMittalNehoranRaz2026], Lemma 2.3. Independent bit/block pairs yield a
deterministic bit-query tree with the original depth budget and no increase in
joint mean absolute error. Outputs in the unit interval are preserved. -/
theorem derandomize_independent_block_pairs {n m : ℕ}
    (p : Fin n → FinDist (Bool × (Fin m → Bool)))
    (tree : ResponseTree (n * m) Bool) (f : (Fin n → Bool) → ℝ)
    (hrange : ∀ input, tree.eval input ∈ Set.Icc (0 : ℝ) 1) :
    let input := coordinateProduct (fun i => marginalBit (p i))
    ∃ result : ResponseTree n Bool, result.depth ≤ tree.depth ∧
      (∀ x, result.eval x ∈ Set.Icc (0 : ℝ) 1) ∧
      input.expect (fun x => |result.eval x - f x|) ≤
        ∑ x : Fin n → Bool, ∑ z : Fin n → Fin m → Bool,
          (∏ i, (p i).prob (x i, z i)) * |tree.eval (flattenBlocks z) - f x| := by
  classical
  let default : Fin m → Bool := fun _ => false
  let seed := coordinateProduct fun i => pairedResponses default (p i)
  let input := coordinateProduct fun i => marginalBit (p i)
  let table := fun (r : Fin n → (Fin m → Bool) × (Fin m → Bool)) i b =>
    selectResponse b (r i)
  obtain ⟨r, _, hdepth, herror⟩ :=
    exists_bit_tree_error_le seed input table (ResponseTree.readBlocks tree) f
  refine ⟨(ResponseTree.readBlocks tree).fixResponses (table r), hdepth.trans (ResponseTree.depth_readBlocks_le tree), ?_, ?_⟩
  · intro x
    rw [ResponseTree.eval_fixResponses, ResponseTree.eval_readBlocks]
    exact hrange _
  · change input.expect _ ≤ _
    refine herror.trans_eq ?_
    simp only [FinDist.expect, ResponseTree.eval_readBlocks]
    exact conditional_table_joint_expectation default p (fun x z => |tree.eval (flattenBlocks z) - f x|)

end Qatlib.Papers.AADistrib26
