/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.ComplexTests
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.MatrixEntry

@[expose] public section

/-!
# Separated marginals approach a product entry by entry

For a collection of sites at pairwise distance at least v, iterate
Equation (24) with one site on one side and all remaining sites on
the other. The latter support need not be connected.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EntryProduct

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.MatrixEntry

variable {N d : ℕ} {S : Finset (Fin N)} {ψ : State (Bits N)}
    {p : Fin N ↪ (Fin d → ℤ)} {C v : ℝ}

/-- Distances use the original site coordinates. -/
def Separated (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v ≤ (LatticeSupport.manhattan (p j) (p i) : ℝ)

/-- Entrywise product of the one-site marginals in the original order. -/
def independent (ψ : State (Bits N)) (S : Finset (Fin N)) :
    Matrix (S → Bool) (S → Bool) ℂ :=
  Matrix.of fun x y => ∏ i : S, qubit ψ i (x i) (y i)

private theorem unit (hψ : ‖ψ‖ = 1) (S : Finset (Fin N)) (x y : Bits N) :
    ‖inner ℂ ψ (act (read S x y) ψ)‖ ≤ 1 := by
  have hm : ‖act (read S x y) ψ‖ ≤ ‖read S x y‖ * ‖ψ‖ := Matrix.l2_opNorm_mulVec _ _
  apply (norm_inner_le_norm _ _).trans
  simpa [hψ] using hm.trans (mul_le_mul_of_nonneg_right (contraction S x y) (norm_nonneg ψ))

private theorem telescope (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hv : 0 ≤ v) (hs : Separated p v S) (x y : Bits N) :
    ‖inner ℂ ψ (act (read S x y) ψ) - ∏ i ∈ S, qubit ψ i (x i) (y i)‖ ≤
      4 * S.card * Real.exp (-v / C) := by
  induction S using Finset.induction_on with
  | empty => simp [MatrixEntry.empty,act_one,inner_self_eq_norm_sq_to_K,hψ]
  | @insert i T hi ih =>
    have hd : Disjoint ({i} : Finset (Fin N)) T := Finset.disjoint_singleton_left.mpr hi
    have hg : ∀ a ∈ ({i} : Finset (Fin N)), ∀ b ∈ T,
        v ≤ (LatticeSupport.manhattan (p b) (p a) : ℝ) := by
      intro a ha b hb
      obtain rfl := Finset.mem_singleton.mp ha
      exact hs _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hb)
        (by rintro rfl; contradiction)
    have ht : Separated p v T := fun _ ha _ hb =>
      hs _ (Finset.mem_insert_of_mem ha) _ (Finset.mem_insert_of_mem hb)
    have hk := ComplexTests.bound (A := read {i} x y) (B := read T x y)
      hc hv hd hg ⟨_,rfl⟩ ⟨_,rfl⟩
      (contraction {i} x y) (contraction T x y)
    rw [connectedCorrelation,MatrixEntry.join hd,Finset.singleton_union,MatrixEntry.single] at hk
    let z := qubit ψ i (x i) (y i)
    have hz : ‖z‖ ≤ 1 := by simpa only [MatrixEntry.single] using unit hψ {i} x y
    let a := inner ℂ ψ (act (read T x y) ψ)
    let b := ∏ j ∈ T, qubit ψ j (x j) (y j)
    have hsmall : ‖z * a - z * b‖ ≤ 4 * T.card * Real.exp (-v / C) := by
      rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (ih ht)
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have he := dist_triangle (inner ℂ ψ (act (read (insert i T) x y) ψ)) (z * a) (z * b)
    simp only [dist_eq_norm] at he
    exact he.trans ((add_le_add hk hsmall).trans_eq (by ring))

private theorem extend (S : Finset (Fin N)) (z : S → Bool) : ∃ x : Bits N, bits S x = z :=
  ⟨fun i => if h : i ∈ S then z ⟨i,h⟩ else false,
    funext fun i => by simp [bits,i.property]⟩

/-- Every entry has magnitude at most one, and the discrepancy from
the product entry grows at most linearly in the selected site count. -/
theorem bound (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hv : 0 ≤ v) (hs : Separated p v S) (u w : S → Bool) :
    ‖LatticeSupport.marginal S ψ u w‖ ≤ 1 ∧
    ‖LatticeSupport.marginal S ψ u w - independent ψ S u w‖ ≤
      4 * S.card * Real.exp (-v / C) := by
  obtain ⟨x,rfl⟩ := extend S u
  obtain ⟨y,rfl⟩ := extend S w
  rw [← expectation]
  refine ⟨unit hψ S x y,?_⟩
  have hp : independent ψ S (bits S x) (bits S y) = ∏ i ∈ S, qubit ψ i (x i) (y i) :=
    Finset.prod_coe_sort S (fun i => qubit ψ i (x i) (y i))
  rw [hp]
  exact telescope hψ hc hv hs x y

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EntryProduct
