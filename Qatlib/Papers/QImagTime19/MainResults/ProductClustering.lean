/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

@[expose] public section

/-!
# Product states satisfy the correlation assumption at every positive length

Factorization across a physical cut makes the connected correlation
zero for operators on opposite sides. In particular Equation (24)
of arXiv:1901.07653v3 imposes no positive lower bound on the parameter
C for a trajectory consisting of product states.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ProductClustering

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment
open Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

universe u
variable {ι E D : Type u} [Fintype ι] [Fintype E] [Fintype D]

private theorem product_trace (x x' : E → ℂ) (y y' : D → ℂ) :
    ((vecMulVec x y)ᴴ * vecMulVec x' y').trace =
      (star x ⬝ᵥ x') * (star y ⬝ᵥ y') := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, star_mul, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Factorized amplitudes imply vanishing connected correlation across
the cut. No normalization choices for the individual factors are needed. -/
theorem separated [DecidableEq ι] [DecidableEq E] [DecidableEq D] (e : ι ≃ E × D)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) {x : E → ℂ} {y : D → ℂ}
    (hp : amplitude e ψ = vecMulVec x y)
    (A : Matrix D D ℂ) (B : Matrix E E ℂ) :
    connectedCorrelation ψ (lift e A) (exterior e B) = 0 := by
  have hn := trace_one e hψ
  rw [reduced, Matrix.trace_mul_comm, hp, product_trace] at hn
  rw [connectedCorrelation, act_mul, inner_trace e, inner_trace e ψ (act (lift e A) ψ),
    inner_trace e ψ (act (exterior e B) ψ)]
  simp only [amplitude_act, outside_action, hp]
  rw [Matrix.mul_vecMulVec B x y, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
    product_trace, product_trace, product_trace]
  linear_combination -(star x ⬝ᵥ (B *ᵥ x)) * (star y ⬝ᵥ (y ᵥ* Aᵀ)) * hn

variable {N d : ℕ}

/-- A tensor product in the original coordinate order. -/
def Product (ψ : State (Bits N)) : Prop :=
  ∃ a : Fin N → Bool → ℂ, ∀ x, amp ψ x = ∏ i, a i (x i)

/-- The inside and the outside factors of any product state. -/
theorem across {ψ : State (Bits N)} (hp : Product ψ) (S : Finset (Fin N)) :
    ∃ x y, amplitude (splitSites S) ψ = vecMulVec x y := by
  obtain ⟨a,ha⟩ := hp
  refine ⟨fun w => ∏ i : {j // j ∉ S}, a i.val (w i),
    fun w => ∏ i : {j // j ∈ S}, a i.val (w i), ?_⟩
  ext x y
  let z := (splitSites S).symm (x,y)
  have hs : (splitSites S) z = (x,y) := (splitSites S).apply_symm_apply _
  change amp ψ z = _
  rw [ha, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S), mul_comm]
  have h₁ (i : {j // j ∉ S}) : z i.val = x i :=
    congrFun (congrArg Prod.fst hs) i
  have h₂ (i : S) : z i.val = y i :=
    congrFun (congrArg Prod.snd hs) i
  simp only [h₁, h₂, Matrix.vecMulVec_apply]
  congr 3
  exact Subsingleton.elim _ _

/-- The correlation hypothesis holds for all choices of the length
parameter, all positions of the sites, and every disjoint cut. -/
theorem all_lengths {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (hp : Product ψ)
    (p : Fin N ↪ (Fin d → ℤ)) (C : ℝ) : Clustering p C ψ := by
  intro S T hst v _ _ A ha _ B _
  obtain ⟨M,rfl⟩ := enlarge hst ha
  obtain ⟨x,y,he⟩ := across hp T
  rw [separated _ hψ he M B, norm_zero]
  positivity

end Qatlib.Papers.QImagTime19.MainResults.ProductClustering
