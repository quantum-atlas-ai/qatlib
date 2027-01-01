/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.CutProduct
public import Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution
import Qatlib.Papers.QImagTime19.MainResults.BackwardTest

@[expose] public section

/-!
# Sites untouched by every Hamiltonian term

In the ordered, normalized product of arXiv:1901.07653v3,
Equation (23), each inactive qubit retains its original pure state.
The proof holds for every prefix without a clustering hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.CutProduct

variable {N m : ℕ} [NeZero m] {ψ₀ : State (Bits N)} {u : Fin N → State Bool}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

private theorem factor (hinit : ∀ x, amp ψ₀ x = ∏ i, amp (u i) (x i))
    (hs : ∀ j, Supported (S j) (H j)) (τ : ℝ) (L : ℕ) {i : Fin N} (hi : i ∉ active S) :
    let T : Finset (Fin N) := {i}
    let e := (splitSites T).trans (Equiv.prodComm _ _)
    ∃ y, amplitude e (trotterSeq H τ ψ₀ L) =
      vecMulVec (part u (fun j => j ∈ T)) y := by
  intro T e
  induction L with
  | zero => exact ⟨_,CutProduct.reverse T hinit⟩
  | succ l ih =>
    obtain ⟨y,hy⟩ := ih
    have hd : Disjoint (S (index m l)) T := by
      refine Finset.disjoint_right.mpr fun j hj h => hi ?_
      obtain rfl := Finset.mem_singleton.mp hj
      exact mem_active.mpr ⟨_,h⟩
    have hw : Supported (S (index m l)) (filterOp (trotterFactor H l) τ) :=
      (supported_effect (hs (index m l)) τ).1
    obtain ⟨V,hV⟩ := BackwardTest.as_exterior hd hw
    let φ := act (filterOp (trotterFactor H l) τ) (trotterSeq H τ ψ₀ l)
    have hv : amplitude e φ = vecMulVec (part u (fun j => j ∈ T)) (y ᵥ* Vᵀ) := by
      have hg : filterOp (trotterFactor H l) τ = lift e V := hV
      rw [show φ = act (lift e V) (trotterSeq H τ ψ₀ l) from congrArg
        (fun A => act A (trotterSeq H τ ψ₀ l)) hg,amplitude_act,hy,Matrix.vecMulVec_mul]
    refine ⟨((‖φ‖ : ℝ) : ℂ)⁻¹ • (y ᵥ* Vᵀ),?_⟩
    rw [Matrix.vecMulVec_smul,← hv]
    ext a b
    rfl

private theorem part_single (u : Fin N → State Bool) (i : Fin N) (b : Bool) :
    part u (fun j => j ∈ ({i} : Finset (Fin N))) ((oneSite i).symm b) = amp (u i) b := by
  let _ : Unique {j // j ∈ ({i} : Finset (Fin N))} :=
    ⟨⟨⟨i,Finset.mem_singleton_self _⟩⟩,fun j => Subtype.ext (Finset.mem_singleton.mp j.property)⟩
  unfold part
  have he := Subsingleton.elim (Subtype.fintype (fun j => j ∈ ({i} : Finset (Fin N))))
    (Finset.Subtype.fintype ({i} : Finset (Fin N)))
  rw [he,Fintype.prod_unique]
  rfl

/-- A full matrix identity on every inactive qubit in the given order. -/
theorem unchanged (hψ : ‖ψ₀‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (hinit : ∀ x, amp ψ₀ x = ∏ i, amp (u i) (x i))
    (hs : ∀ j, Supported (S j) (H j)) (τ : ℝ) (L : ℕ) {i : Fin N} (hi : i ∉ active S) :
    qubit (trotterSeq H τ ψ₀ L) i = pureDensity (u i) := by
  obtain ⟨y,hy⟩ := factor hinit hs τ L hi
  have hn := CutProduct.normalized hu (fun j => j ∈ ({i} : Finset (Fin N)))
  have hf := Subsingleton.elim (Subtype.fintype (fun j => j ∈ ({i} : Finset (Fin N))))
    (Finset.Subtype.fintype ({i} : Finset (Fin N)))
  rw [hf] at hn
  have he := CutProduct.first _ (trotterSeq_norm_eq_one H τ hψ L) hn hy
  rw [qubit,LatticeSupport.marginal_eq,he]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,part_single]
  rfl

/-- Each site outside the entire active set passes the projection
test with probability one using its given input vector. -/
theorem outside (hψ : ‖ψ₀‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (hinit : ∀ x, amp ψ₀ x = ∏ i, amp (u i) (x i))
    (hs : ∀ j, Supported (S j) (H j)) (τ : ℝ) (L : ℕ) :
    ∀ i, i ∉ active S →
      (inner ℂ (u i) (act (qubit (trotterSeq H τ ψ₀ L) i) (u i))).re = 1 := by
  intro i hi
  have hm : star (amp (u i)) ⬝ᵥ amp (u i) = 1 := by
    rw [dotProduct_comm]
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u i)
    rw [EuclideanSpace.inner_eq_star_dotProduct,hu] at h
    exact h.trans (by norm_num)
  have ha : act (pureDensity (u i)) (u i) = u i := by
    ext j
    change (vecMulVec (amp (u i)) (star (amp (u i))) *ᵥ amp (u i)) j = _
    rw [Matrix.vecMulVec_mulVec,hm]
    simp
  rw [unchanged hψ hu hinit hs τ L hi,ha,inner_self_eq_norm_sq_to_K,hu]
  norm_num

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
