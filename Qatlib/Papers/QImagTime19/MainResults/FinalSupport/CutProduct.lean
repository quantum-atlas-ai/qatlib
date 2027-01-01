/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SiteInput

@[expose] public section

/-!
# Product factors on selected and unselected sites

The factors keep the given physical coordinate order. This lets a
single local unitary change a whole collection of factors while
leaving the exterior amplitudes exactly unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.CutProduct

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment

variable {N : ℕ} {u : Fin N → State Bool} {ψ : State (Bits N)}

/-- Product amplitudes on the sites satisfying the physical predicate P. -/
def part (u : Fin N → State Bool) (P : Fin N → Prop) [DecidablePred P]
    (x : {i // P i} → Bool) : ℂ := ∏ i : {j // P j}, amp (u i) (x i)

/-- The row factor has mass one for any choice of normalized sites. -/
theorem normalized (hu : ∀ i, ‖u i‖ = 1) (P : Fin N → Prop) [DecidablePred P] :
    part u P ⬝ᵥ star (part u P) = 1 := by
  let v (i : {j // P j}) := u i
  have hv : ‖tensor v‖ = 1 := by simp [tensor_norm,v,hu]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tensor v)
  rw [EuclideanSpace.inner_eq_star_dotProduct,hv] at h
  rw [show part u P = (tensor v).ofLp from rfl,h]
  norm_num

/-- A normalized vector with product amplitudes across a cut has the
pure density of the prescribed normalized first factor as its marginal. -/
theorem first {ι E D : Type} [Fintype ι] [Fintype E] [Fintype D]
    (e : ι ≃ E × D) {φ : State ι} (hφ : ‖φ‖ = 1)
    {a : E → ℂ} {b : D → ℂ} (ha : a ⬝ᵥ star a = 1)
    (hf : amplitude e φ = vecMulVec a b) :
    reduced (amplitude e φ) = vecMulVec a (star a) := by
  have ht := trace_one e hφ
  have he : reduced (amplitude e φ) = (b ⬝ᵥ star b) • vecMulVec a (star a) := by
    rw [reduced,hf,Matrix.conjTranspose_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul]
  rw [he,Matrix.trace_smul,Matrix.trace_vecMulVec,ha,smul_eq_mul,mul_one] at ht
  rw [he,ht,one_smul]

/-- An arbitrary joint factor on S times the given product outside S. -/
theorem joined (S : Finset (Fin N)) {b : (S → Bool) → ℂ}
    (hb : ∀ x, amp ψ x = b (fun j : S => x j) * ∏ i ∈ Sᶜ, amp (u i) (x i)) :
    amplitude (splitSites S) ψ = vecMulVec (part u (fun i => i ∉ S)) b := by
  ext x y
  let z := (splitSites S).symm (x,y)
  have he : (splitSites S) z = (x,y) := (splitSites S).apply_symm_apply _
  have hx (i : {j // j ∉ S}) : z i.val = x i := congrFun (congrArg Prod.fst he) i
  have hy : (fun i : S => z i) = y := congrArg Prod.snd he
  change amp ψ z = _
  rw [hb,hy,mul_comm,Matrix.vecMulVec_apply]
  rw [Finset.prod_subtype (p := fun i => i ∉ S) (F := inferInstance) _
    (fun i => Finset.mem_compl (s := S) (a := i))]
  simp only [part,hx]

/-- Exact product decomposition on both sides of the cut. -/
theorem split (S : Finset (Fin N)) (h : ∀ x, amp ψ x = ∏ i, amp (u i) (x i)) :
    amplitude (splitSites S) ψ =
      vecMulVec (part u (fun i => i ∉ S)) (part u (fun i => i ∈ S)) := by
  apply joined
  intro x
  rw [h,← Finset.prod_mul_prod_compl S,Finset.prod_subtype (p := fun i => i ∈ S)
    (F := inferInstance) S (fun _ => Iff.rfl)]
  unfold part
  congr 4
  exact Subsingleton.elim _ _

/-- Reversing the two coordinates gives the complementary marginal. -/
theorem reverse (S : Finset (Fin N)) (h : ∀ x, amp ψ x = ∏ i, amp (u i) (x i)) :
    amplitude ((splitSites S).trans (Equiv.prodComm _ _)) ψ =
      vecMulVec (part u (fun i => i ∈ S)) (part u (fun i => i ∉ S)) := by
  ext y x
  change amplitude (splitSites S) ψ x y = _
  rw [split S h,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,mul_comm]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.CutProduct
