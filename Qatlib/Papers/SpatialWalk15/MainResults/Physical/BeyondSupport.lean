/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CommonEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# External energies of the marked driver cannot share a common state

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {H : Matrix V V ℂ} {ψ χ Z : EuclideanSpace ℂ V} {S F : Finset V}
variable {Y : V → EuclideanSpace ℂ V} {e p t : ℝ}


/-- Moving the free part of the marked operator across the inner product. -/
theorem outside_step (hh : H.IsHermitian) (hz : Mode (H-mark i) e σ Z)
    (he : 1+δ ≤ |e|) (hv : ‖χ‖ ≤ 1) :
    (1+δ)*‖⟪Z,χ⟫_ℂ‖ ≤ ‖⟪Z,op H χ⟫_ℂ‖ + ‖χ i‖ + σ := by
  have hf : (e:ℂ)*⟪Z,χ⟫_ℂ =
      (⟪Z,op H χ⟫_ℂ - ⟪op (mark i) Z,χ⟫_ℂ) -
        ⟪op (shifted (H-mark i) e) Z,χ⟫_ℂ := by
    rw [shifted_eval,map_sub,_root_.sub_apply,inner_sub_left,inner_sub_left,
      inner_smul_left,Complex.conj_ofReal,test_hermitian hh]
    ring
  have ht : ‖⟪op (mark i) Z,χ⟫_ℂ‖ ≤ ‖χ i‖ := by
    rw [← inner_conj_symm,Complex.norm_conj]
    exact mark_cross hz.1 _ _
  have hu := (norm_inner_le_norm (𝕜 := ℂ) (op (shifted (H-mark i) e) Z) χ).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hz.2)
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,hf]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ht)) hu)

/-- Total overlap of a family of approximate modes with one test vector. -/
def weightAt (S : Finset V) (Y : V → EuclideanSpace ℂ V) (χ : EuclideanSpace ℂ V) :=
  ∑ i ∈ S, ‖⟪Y i,χ⟫_ℂ‖

/-- Large energies force the total overlap down under the free contraction.
Taking the supremum over the unit ball closes the estimate without
a choice of eigenbasis or a cutoff on high powers. -/
theorem outside_total (hh : H.IsHermitian) (hk : ∀ v, ‖op H v‖ ≤ ‖v‖)
    (hd : 0 < δ) (hm : 0 ≤ M) (hn : (Fintype.card V:ℝ) ≤ M^2)
    (hy : ∀ i ∈ S, ∃ e, Mode (H-mark i) e σ (Y i) ∧ 1+δ ≤ |e|)
    (hv : ‖χ‖ ≤ 1) :
    δ*weightAt S Y χ ≤ M+S.card*σ := by
  let U : Set ℝ := {z | ∃ v, ‖v‖ ≤ 1 ∧ z = weightAt S Y v}
  have hu : U.Nonempty := ⟨_,0,by simp,rfl⟩
  have hb : BddAbove U := by
    refine ⟨S.card,?_⟩
    rintro _ ⟨v,hv',rfl⟩
    have hx (i) (hi : i ∈ S) : ‖⟪Y i,v⟫_ℂ‖ ≤ 1 := by
      obtain ⟨_,hz,_⟩ := hy i hi
      exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv').trans hz.1)
    simpa [weightAt] using Finset.sum_le_sum hx
  have hsup (v) (h : ‖v‖ ≤ 1) : weightAt S Y v ≤ sSup U := le_csSup hb ⟨v,h,rfl⟩
  have hl : (1+δ)*sSup U ≤ sSup U+M+S.card*σ := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    apply csSup_le hu
    rintro _ ⟨v,hv',rfl⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hs (i) (hi : i ∈ S) :
        (1+δ)*‖⟪Y i,v⟫_ℂ‖ ≤ ‖⟪Y i,op H v⟫_ℂ‖ + ‖v i‖ + σ := by
      obtain ⟨_,hz,he⟩ := hy i hi
      exact outside_step hh hz he hv'
    have ht := Finset.sum_le_sum hs
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      nsmul_eq_mul] at ht
    exact ht.trans (add_le_add_left (add_le_add (hsup _ ((hk v).trans hv'))
      (coordinates_le hv' S hm hn)) _)
  exact (mul_le_mul_of_nonneg_left (hsup χ hv) hd.le).trans (by linarith)

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
