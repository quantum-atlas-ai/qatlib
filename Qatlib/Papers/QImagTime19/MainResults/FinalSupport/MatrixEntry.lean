/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Setup

@[expose] public section

/-!
# Read individual entries of a physical marginal

A matrix unit on selected sites has norm at most one on the original
register. On disjoint sites the product of the two readouts is the
matrix unit on their union. The identities also cover empty supports.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.MatrixEntry

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

variable {N : ℕ} {S T : Finset (Fin N)}

/-- Restriction to the physical sites, with their original labels. -/
def bits (S : Finset (Fin N)) (x : Bits N) : S → Bool := fun i => x i

/-- The lifted matrix unit whose expectation gives row x, column y. -/
def read (S : Finset (Fin N)) (x y : Bits N) : Matrix (Bits N) (Bits N) ℂ :=
  lift (splitSites S) (Matrix.single (bits S y) (bits S x) 1)

private def patch (S : Finset (Fin N)) (x u : Bits N) : Bits N :=
  fun i => if i ∈ S then x i else u i

private theorem patch_iff (S : Finset (Fin N)) (x u v : Bits N) :
    patch S x u = v ↔
      (fun i : {i // i ∉ S} => u i) = (fun i : {i // i ∉ S} => v i) ∧ bits S x = bits S v := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => (ite_eq_right i.property).symm,funext fun i => (ite_eq_left i.property).symm⟩
  · rintro ⟨ho,hi⟩
    funext i
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (congrFun hi ⟨i,h⟩)
    · exact (ite_eq_right h).trans (congrFun ho ⟨i,h⟩)

private theorem row (S : Finset (Fin N)) (x y u v : Bits N) :
    read S x y u v = if bits S y = bits S u then
      if patch S x u = v then 1 else 0 else 0 := by
  rw [read,splitSites_apply,Matrix.single_apply]
  change (if _ then if bits S y = bits S u ∧ bits S x = bits S v then _ else _ else _) = _
  simp only [patch_iff]
  split_ifs <;> first | rfl | tauto

/-- Readouts on disjoint domains multiply without changing the labels. -/
theorem join (h : Disjoint S T) (x y : Bits N) :
    read S x y * read T x y = read (S ∪ T) x y := by
  ext u v
  have hb : bits (S ∪ T) y = bits (S ∪ T) u ↔ bits S y = bits S u ∧ bits T y = bits T u := by
    simp only [bits,funext_iff,Subtype.forall,Finset.mem_union,or_imp,forall_and]
  have hc : bits T (patch S x u) = bits T u :=
    funext fun i => ite_eq_right (Finset.disjoint_right.mp h i.property)
  have hp : patch T x (patch S x u) = patch (S ∪ T) x u := by
    funext i
    simp only [patch,Finset.mem_union]
    split_ifs <;> first | rfl | tauto
  rw [Matrix.mul_apply,row]
  simp only [hb]
  by_cases hs : bits S y = bits S u
  · simp only [row,hs,↓reduceIte,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      hc,hp,true_and]
  · simp only [row,hs,↓reduceIte,zero_mul,Finset.sum_const_zero,false_and]

/-- Every lifted matrix unit is a contraction. -/
theorem contraction (S : Finset (Fin N)) (x y : Bits N) : ‖read S x y‖ ≤ 1 := by
  have h (z : Bits N) : ‖read S x z‖ * ‖read S x z‖ = ‖read S x x‖ := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, read, lift_adjoint,
      lift_mul, Matrix.conjTranspose_single, Matrix.single_mul_single_same, star_one, one_mul]
    rfl
  have hp : ‖read S x x‖ ≤ 1 := by nlinarith [h x]
  nlinarith [h y]

/-- The matrix-unit expectation is the requested physical entry. -/
theorem expectation (ψ : State (Bits N)) (S : Finset (Fin N)) (x y : Bits N) :
    inner ℂ ψ (act (read S x y) ψ) = LatticeSupport.marginal S ψ (bits S x) (bits S y) := by
  let e := (splitSites S).trans (Equiv.prodComm _ _)
  let A := Matrix.single (bits S y) (bits S x) (1 : ℂ)
  have ht := FilterIdentity.test e A ψ
  rw [LatticeSupport.marginal_eq]
  exact ht.symm.trans ((Matrix.trace_single_mul _ _ _ _).trans (one_smul _ _))

/-- In particular a single site is tested using the original bit. -/
theorem single (ψ : State (Bits N)) (i : Fin N) (x y : Bits N) :
    inner ℂ ψ (act (read {i} x y) ψ) = qubit ψ i (x i) (y i) := by
  have he (z : Bits N) : (oneSite i).symm (z i) = bits {i} z :=
    (oneSite i).symm_apply_apply (bits {i} z)
  rw [expectation,qubit,Matrix.submatrix_apply,he,he]

/-- The empty readout is the identity, even when the register is empty. -/
theorem empty (x y : Bits N) : read ∅ x y = 1 := by
  ext u v
  have hp : patch ∅ x u = u := by funext i; simp [patch]
  rw [row,ite_eq_left (Subsingleton.elim _ _),hp,Matrix.one_apply]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.MatrixEntry
