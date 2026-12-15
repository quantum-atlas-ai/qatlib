/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.WalkFind.QRAMModel.TruncatedDataStructureBadMass
public import Qatlib.Papers.AADistrib26.MainResults.DecisionTreeDerandomization

/-!
# Bit costs of the oracle reads of an adaptive simulation tree

[AaronsonAmbainis2014], Theorem 24 and [BlancDocterStrassleTan2026], §10.
The processor executes the actual public RAM address reader for each adaptive request. This
counts address parsing, memory reads and output of each returned bit. The cost of constructing
the tree and finding its next query belongs to the uniform simulation algorithm.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion

open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.WalkFind.QRAMModel
open Qatlib.Papers.AADistrib26

/-- Encode the low w bits of a nonnegative address, most significant first, with zero padding. -/
def addressBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,i => addressBits w (i/2) ++ [decide (i%2=1)]

/-- Writing an address in the fixed-width representation produces exactly w bits. -/
theorem length_addressBits (w i : ℕ) : (addressBits w i).length=w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => simp [addressBits,ih]

/-- The address presented to the RAM refers to the exact desired memory cell. -/
theorem binaryAddress_addressBits (w i : ℕ) (hi : i<2^w) : binaryAddress (addressBits w i)=i := by
  induction w generalizing i with
  | zero => simp at hi; simp [addressBits,binaryAddress,hi]
  | succ w ih =>
    have hk : i/2<2^w := by rw [pow_succ] at hi; omega
    have append (v : List Bool) (b : Bool) : binaryAddress (v++[b]) =
        2*binaryAddress v+(if b then 1 else 0) := by simp [binaryAddress,List.foldl_append]
    rw [addressBits,append,ih (i/2) hk]
    by_cases h : i%2=1 <;> simp [h] <;> omega

/-- Process one request by interpreting the seven-instruction public bit RAM machine. -/
noncomputable def readCell (w : ℕ) (memory : ℕ → Bool) (i : ℕ) : Bool × ℕ :=
  let q : RAMConfiguration := ⟨0,[],memory,addressBits w i,[]⟩
  let r := ramRun dataAddressReader q (2*w+3)
  (r.1.output.head?.getD false,r.2)

/-- Every read on an arbitrary fixed oracle memory is correct and has quadratic bit cost in
the address width, independent of the number of oracle cells. -/
theorem readCell_spec (w i : ℕ) (hi : i<2^w) (memory : ℕ → Bool) :
    (readCell w memory i).1=memory i ∧ (readCell w memory i).2≤(w+1)*(8+w)+4 := by
  obtain ⟨hv,hc⟩ := dataAddressReader_run (addressBits w i) [] memory []
  simp only [length_addressBits,List.nil_append,List.length_nil,Nat.add_zero] at hv hc
  dsimp only [readCell]
  rw [hv]
  exact ⟨by simp [binaryAddress_addressBits w i hi],hc⟩

/-- Run all adaptive tree requests through the bit RAM, returning its prediction together
with the accumulated actual read-subroutine bit costs. -/
noncomputable def readTree {n : ℕ} (w : ℕ) (memory : ℕ → Bool) : ResponseTree n Bool → ℝ × ℕ
  | .leaf r => (r,0)
  | .query i k =>
    let q := readCell w memory i.val
    let tail := readTree w memory (k q.1)
    (tail.1,q.2+tail.2)

/-- Reading an n-bit oracle with w-bit addresses realizes the tree's value at total lookup
cost at most its depth times the specified single-read bound. -/
theorem readTree_spec {n : ℕ} (w : ℕ) (hn : n≤2^w) (memory : ℕ → Bool)
    (tree : ResponseTree n Bool) :
    (readTree w memory tree).1=tree.eval (fun i => memory i.val) ∧
    (readTree w memory tree).2 ≤ tree.depth*((w+1)*(8+w)+4) := by
  induction tree with
  | leaf r => exact ⟨rfl,by simp [readTree,ResponseTree.depth]⟩
  | query i k ih =>
    have h := readCell_spec w i.val (i.isLt.trans_le hn) memory
    have tail := ih (memory i.val)
    have depth := Finset.le_sup (f:=fun b : Bool => (k b).depth) (Finset.mem_univ (memory i.val))
    simp only [readTree,ResponseTree.eval,ResponseTree.depth,h.1]
    refine ⟨tail.1,?_⟩
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add h.2 (tail.2.trans (Nat.mul_le_mul_right _ depth))

end Qatlib.Papers.Influence26.OracleCompletion
