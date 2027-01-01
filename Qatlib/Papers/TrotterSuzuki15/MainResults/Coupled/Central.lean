/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Model
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Canonical first moments and orthogonality of the two sectors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


/-- Additivity of a commutator across a sum in the first slot. -/
theorem left_sum {I : Type} (s : Finset I) (F : I → Operator D) (A : Operator D) :
    ad (∑ i ∈ s, F i) A = ∑ i ∈ s, ad (F i) A := by
  rw [reverse_ad,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (reverse_ad _ _).symm

/-- A bracket in the first slot distributes across products. -/
theorem left_product (A B C : Operator D) : ad (A*B) C = A*ad B C + ad A C*B := by
  simp only [ad,LinearMap.coe_mk,AddHom.coe_mk]
  noncomm_ring

/-- A single quadratic shear transforms a first moment linearly
when the canonical bracket is a scalar multiple of the identity. -/
theorem square_action {Q B : Operator D} {z : ℂ}
    (h : ad Q B = z • (1 : Operator D)) :
    ad (square Q) B = (-Complex.I*z) • Q := by
  rw [square,left_scalar,left_product,h,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
    ← add_smul,← mul_smul,show -Complex.I/2*(z+z) = -Complex.I*z by ring]

/-- Commuting with a coordinate implies commuting with its square. -/
theorem square_zero {Q B : Operator D} (h : ad Q B = 0) : ad (square Q) B = 0 := by
  rw [square,left_scalar,left_product,h,mul_zero,zero_mul,zero_add,smul_zero]

/-- Commuting with a coordinate implies commuting with its
quadratic skew generator in the second slot as well. -/
theorem fixed_square {Q B : Operator D} (h : ad B Q = 0) : ad B (square Q) = 0 := by
  rw [square,right_scalar,derivation,h,mul_zero,zero_mul,zero_add,smul_zero]

/-- A canonical scalar commutator pattern, including the case
of two families in the same direction when z=0. -/
def Central (x p : Fin M → Operator D) (z : ℂ) :=
  ∀ i j, ad (x i) (p j) = if i = j then z • (1 : Operator D) else 0

variable {z : ℂ}

/-- The unnormalized collective coordinate has the same central
bracket with each individual conjugate momentum. -/
theorem Central.total (h : Central x p z) (i : Fin M) :
    ad (∑ j, x j) (p i) = z • (1 : Operator D) := by
  rw [left_sum]
  simp [show ∀ j, ad (x j) (p i) = if j = i then z • (1 : Operator D) else 0 from fun j => h j i]

/-- Bracket of a diagonal shear with an individual canonical variable. -/
theorem Central.diagonal (h : Central x p z) (i : Fin M) :
    ad (diagonalPart x) (p i) = (-Complex.I*z) • x i := by
  rw [diagonalPart,left_sum,Finset.sum_eq_single i]
  · exact square_action (by rw [h,ite_eq_left rfl])
  · intro j _ hj
    exact square_zero (by rw [h,ite_eq_right hj])
  simp

/-- The collective part acts on each individual variable by the
same normalized coordinate sum. -/
theorem Central.center (h : Central x p z) (i : Fin M) :
    ad (collective x) (p i) = (M:ℝ)⁻¹ • ((-Complex.I*z) • (∑ j, x j)) := by
  rw [collective,ad_scale,square_action (h.total i)]

/-- On the collective coordinate, the diagonal and collective
generators have the same infinitesimal action. -/
theorem Central.center_sum (h : Central x p z) (hm : 0 < M) :
    ad (collective x) (∑ i, p i) = (-Complex.I*z) • (∑ i, x i) := by
  rw [map_sum]
  simp only [h.center,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (show (M:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')]

/-- The relative part commutes with the full collective coordinate. -/
theorem Central.relative_sum (h : Central x p z) (hm : 0 < M) :
    ad (relative x) (∑ i, p i) = 0 := by
  rw [relative,left_sub,h.center_sum hm,map_sum]
  simp only [h.diagonal,Finset.smul_sum,sub_self]

/-- The relative generator also commutes with the collective square. -/
theorem Central.separated (h : Central x p z) (hm : 0 < M) :
    ad (relative x) (collective p) = 0 := by
  rw [collective,map_smul,fixed_square (h.relative_sum hm),smul_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
