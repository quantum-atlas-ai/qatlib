/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LevelBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An ordered bottom pair with a gap to the rest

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Complete diagonalization with two low levels counted with multiplicity.
The pair may be degenerate. Every other level is at least one half
above the second, and clustered near zero. -/
def Doublet (H : Matrix V V ℂ) (η : ℝ) :=
  ∃ (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (E : V → ℝ) (i j : V),
    (∀ k, op H (e k) = (E k:ℂ) • e k) ∧ i ≠ j ∧ E i ≤ E j ∧
    |E i+1| ≤ 2*η ∧ |E j+1| ≤ 2*η ∧
    ∀ k, k ≠ i → k ≠ j → E j+1/2 ≤ E k ∧ |E k| ≤ 17*η

omit [Fintype V] [DecidableEq V] in
/-- Order the two low labels, allowing an energy tie. -/
theorem order_low (E : V → ℝ) (h : ∃ i j, i ≠ j ∧ E i ≤ 1/8 ∧ E j ≤ 1/8) :
    ∃ i j, i ≠ j ∧ E i ≤ E j ∧ E i ≤ 1/8 ∧ E j ≤ 1/8 := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  rcases le_total (E i) (E j) with he | he
  · exact ⟨i,j,hij,he,hi,hj⟩
  exact ⟨j,i,hij.symm,he,hj,hi⟩

/-- Resolve the gap to the rest while making no assumption about the
internal splitting. The error is the sum of the single-site overlap
and the operator error in the free Hamiltonian. -/
theorem doublet_of_shift [Nonempty V] (hf : shifted A (-1) = pairFrame H s w)
    (hh : H.IsHermitian) (hs : ‖s‖ = 1) (hw : ‖w‖ = 1)
    (ho : ‖⟪w,s⟫_ℂ‖ ≤ ε) (hb : ∀ x, ‖op H x‖ ≤ b * ‖x‖)
    (hl : ε+b ≤ 1/64) : Doublet A (ε+b) := by
  have hp := (norm_nonneg _).trans ho
  have hq := hb s
  rw [hs,mul_one] at hq
  have ht := (norm_nonneg _).trans hq
  have hm := pair_hermitian hh s w
  have hx := ray_residual hs hw ho hb
  have hy : ‖op (pairFrame H s w) w‖ ≤ ε+b := by
    rw [pair_swap]
    exact ray_residual hw hs (by rw [← inner_conj_symm,Complex.norm_conj]; exact ho) hb
  have hg := two_low hm hs hw (ho.trans (by linarith)) (hx.trans hl) (hy.trans hl)
  obtain ⟨i,j,hij,he,hi,hj⟩ := order_low _ hg
  have hc := band_card hs hw (fun x => (hb x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hm
  have hr := exhaust_pair _ hc hi hj hij
  have hv (k : V) : ‖op H (hm.eigenvectorBasis k)‖ ≤ b := by
    simpa using hb (hm.eigenvectorBasis k)
  have hu (k : V) (hk : hm.eigenvalues k ≤ 1/8) :
      |hm.eigenvalues k| ≤ 2*(ε+b) :=
    near_level hm (hm.eigenvectorBasis.orthonormal.norm_eq_one k)
      (basis_level hm k) hk hx hy ((hv k).trans (by linarith))
  refine ⟨hm.eigenvectorBasis,fun k => hm.eigenvalues k-1,i,j,?_,hij,
    by linarith,?_,?_,?_⟩
  · intro k
    have hz : op (shifted A (-1)) (hm.eigenvectorBasis k) =
        (hm.eigenvalues k:ℂ) • hm.eigenvectorBasis k := by
      rw [hf]
      exact basis_level hm k
    rw [shifted_eval,sub_eq_iff_eq_add] at hz
    rw [hz,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
    module
  · simpa only [sub_add_cancel] using hu i hi
  · simpa only [sub_add_cancel] using hu j hj
  intro k hki hkj
  have hz := other_level hm (hm.eigenvectorBasis.orthonormal.norm_eq_one k)
    (basis_level hm k) (hr k hki hkj) hx hy hs hw ((hv k).trans (by linarith))
  exact ⟨by linarith [(abs_le.mp (hu j hj)).2,(abs_le.mp hz).1],hz⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
