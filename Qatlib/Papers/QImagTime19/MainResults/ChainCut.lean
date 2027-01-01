/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalFilter
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Open-chain bond bounds for arbitrary sweep order

For a cut of an open chain, all but one bond in a sweep act entirely
on a single side. A two-qubit gate across the cut enlarges a matrix
factorization by at most four. Thus a product input admits a bond
of size at most 4^n across every cut after n sweeps, even with
renormalizations. This is a cutwise alternative to the 2^n claim
following Eq. (43) of arXiv:1901.07653v3. No periodic link crosses
the boundary in this model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ChainCut

open Matrix LocalSupport

/-- An open-chain amplitude matrix factors through one bond of size r. -/
def Bond {L R : Type} (X : Matrix L R ℂ) (r : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K = r ∧
    ∃ (A : Matrix L K ℂ) (B : Matrix K R ℂ), X = A * B

variable {L R : Type} {X : Matrix L R ℂ} {r : ℕ}

/-- A factorization through r values forces flattening rank at most r. -/
theorem Bond.rank_le [Fintype R] (h : Bond X r) : X.rank ≤ r := by
  obtain ⟨K,_,rfl,A,B,rfl⟩ := h
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Product coefficients across this cut need one bond value. -/
theorem product (x : L → ℂ) (y : R → ℂ) : Bond (vecMulVec x y) 1 := by
  refine ⟨Unit, inferInstance, Fintype.card_unit, of fun i _ => x i, of fun _ j => y j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply]

/-- A common scalar, including final normalization, does not require a larger bond. -/
theorem Bond.smul (h : Bond X r) (c : ℂ) : Bond (c • X) r := by
  obtain ⟨K,f,hk,A,B,rfl⟩ := h
  exact ⟨K,f,hk,c • A,B,(Matrix.smul_mul c A B).symm⟩

/-- Any sequence of operators on one side of a fixed cut preserves this bound. -/
theorem Bond.left [Fintype L] (h : Bond X r) (U : Matrix L L ℂ) : Bond (U * X) r := by
  obtain ⟨K,f,hk,A,B,rfl⟩ := h
  exact ⟨K,f,hk,U * A,B,(Matrix.mul_assoc _ _ _).symm⟩

/-- The corresponding right-side operations can also be absorbed into the tensors. -/
theorem Bond.right [Fintype R] (h : Bond X r) (U : Matrix R R ℂ) : Bond (X * U) r := by
  obtain ⟨K,f,hk,A,B,rfl⟩ := h
  exact ⟨K,f,hk,A,B * U,Matrix.mul_assoc _ _ _⟩

/-- Computational basis labels of a nearest-neighbor pair. -/
abbrev Pair := Bool × Bool

/-- Amplitude matrix at a cut. The two adjacent qubits are displayed explicitly. -/
abbrev Cut (E D : Type) := Matrix (E × Bool) (Bool × D) ℂ

variable {E D : Type}

/-- A two-qubit gate on the neighbors at the cut, leaving both outer blocks unchanged. -/
def cross (G : Matrix Pair Pair ℂ) (X : Cut E D) : Cut E D :=
  of fun x y => ∑ a, ∑ b, G (x.2,y.1) (a,b) * X (x.1,a) (b,y.2)

/-- One crossing admits four bond labels per input label, indexed by
the incoming and outgoing values of the left boundary qubit. -/
theorem Bond.crossing {X : Cut E D} (h : Bond X r) (G : Matrix Pair Pair ℂ) :
    Bond (cross G X) (4 * r) := by
  obtain ⟨K,f,rfl,A,B,rfl⟩ := h
  let U : Matrix (E × Bool) (Pair × K) ℂ :=
    of fun x q => if x.2 = q.1.1 then A (x.1,q.1.2) q.2 else 0
  let V : Matrix (Pair × K) (Bool × D) ℂ :=
    of fun q y => ∑ b, G (q.1.1,y.1) (q.1.2,b) * B q.2 (b,y.2)
  refine ⟨Pair × K, inferInstance, by simp [Pair], U,V,?_⟩
  ext x y
  simp only [cross, U, V, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

/-- Regroup the register to put its two central qubits last. -/
def split (E D : Type) : (E × Bool) × (Bool × D) ≃ (E × D) × Pair where
  toFun x := ((x.1.1,x.2.2),(x.1.2,x.2.1))
  invFun y := ((y.1.1,y.2.1),(y.2.2,y.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype E] [Fintype D]

/-- The crossing is the usual two-qubit operator on the original register. -/
theorem physical [DecidableEq E] [DecidableEq D] (G : Matrix Pair Pair ℂ)
    (ψ : State ((E × Bool) × (Bool × D))) :
    amplitude (Equiv.refl _) (act (lift (split E D) G) ψ) =
      cross G (amplitude (Equiv.refl _) ψ) := by
  ext x y
  change (lift (split E D) G *ᵥ ψ.ofLp) (x,y) = _
  rw [Matrix.mulVec, dotProduct, ← (split E D).symm.sum_comp, Fintype.sum_prod_type]
  simp [lift, split, cross, amplitude, amp, ite_mul, Fintype.sum_prod_type, ite_and]

/-- Interleave arbitrary gates on each side with the physical crossing gates.
Single-sided scalar multiples also allow intermediate normalizations. -/
inductive Gate (E D : Type) where
  | left (U : Matrix (E × Bool) (E × Bool) ℂ)
  | right (U : Matrix (Bool × D) (Bool × D) ℂ)
  | pair (G : Matrix Pair Pair ℂ)

/-- Apply the first gate in the list first. Right actions can use the transpose
of the physical matrix on the right half. -/
def execute : List (Gate E D) → Cut E D → Cut E D
  | [], X => X
  | .left U :: gs, X => execute gs (U * X)
  | .right U :: gs, X => execute gs (X * U)
  | .pair G :: gs, X => execute gs (cross G X)

/-- For a given cut, only its own two-site factor is counted. -/
def crossings : List (Gate E D) → ℕ
  | [] => 0
  | .left _ :: gs | .right _ :: gs => crossings gs
  | .pair _ :: gs => crossings gs + 1

/-- The bond growth depends only on the number of contacts across this cut. -/
theorem execute_bond (gs : List (Gate E D)) {X : Cut E D} (h : Bond X r) :
    Bond (execute gs X) (4 ^ crossings gs * r) := by
  induction gs generalizing X r with
  | nil => simpa [execute, crossings] using h
  | cons g gs ih =>
    cases g with
    | left U => exact ih (h.left U)
    | right U => exact ih (h.right U)
    | pair G =>
      rw [execute, crossings, pow_succ, mul_assoc]
      exact ih (h.crossing G)

/-- One crossing per sweep gives the 4^n bound from product input, at any
chosen open cut and with arbitrary ordering on either side. -/
theorem sweeps (gs : List (Gate E D)) {n : ℕ} (h : crossings gs = n)
    (x : E × Bool → ℂ) (y : Bool × D → ℂ) (c : ℂ) :
    let X := c • execute gs (vecMulVec x y)
    Bond X (4 ^ n) ∧ X.rank ≤ 4 ^ n := by
  have hb := (execute_bond gs (product x y)).smul c
  rw [h, mul_one] at hb
  exact ⟨hb,hb.rank_le⟩

end Qatlib.Papers.QImagTime19.MainResults.ChainCut
