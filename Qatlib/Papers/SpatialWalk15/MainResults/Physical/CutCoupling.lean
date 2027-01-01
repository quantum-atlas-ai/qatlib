/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BulkCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Off-diagonal entries after the rank-one subtraction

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

variable {q r₁ : ℝ}

/-- A crude entry estimate requiring no concentration argument. -/
theorem Aligned.crude (h : Aligned H (initial V) v a q b) (hb : b ≤ c)
    (hr : ρ (Fintype.card V) ≤ c) (i : V) :
    ‖⟪ket i,v⟫_ℂ‖ ≤ 5*c := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) (ket i) (v-initial V)
  rw [ket_norm,one_mul,inner_sub_right] at hu
  have he := norm_le_norm_sub_add ⟪ket i,v⟫_ℂ ⟪ket i,initial V⟫_ℂ
  have hs : ‖⟪ket i,initial V⟫_ℂ‖ = ρ (Fintype.card V) := by
    rw [read_ket,initial_at,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (rho_pos (Fintype.card_pos_iff.mpr ⟨i⟩))]
  rw [hs] at he
  linarith [h.close]

/-- Matrix elements between sites with no edge are second-order
after removing the principal term. This includes the diagonal. -/
theorem Aligned.cut_sites (h : Aligned H (initial V) v a q b) (hb : b ≤ c)
    (hr : ρ (Fintype.card V) ≤ c) (hz : H i j = 0) :
    ‖⟪ket i,op (cutTop H v a) (ket j)⟫_ℂ‖ ≤ 50*c^2 := by
  have hp := h.levels.1.trans hb
  have ha : |a| ≤ 2 := by rw [abs_le]; constructor <;> linarith [h.levels.2.1,h.levels.2.2.1]
  rw [cut_apply,inner_sub_right,read_site,hz,zero_sub,norm_neg,inner_smul_right,
    inner_smul_right,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    ← inner_conj_symm v (ket j),Complex.norm_conj]
  refine (mul_le_mul ha (mul_le_mul (h.crude hb hr j) (h.crude hb hr i)
    (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans_eq ?_
  ring

/-- The physical sender-to-center coupling cancels at first order
when using the residual adjacency of equation 50 in equation 5. -/
theorem Aligned.cut_center (h : Aligned H (initial V) v a q b) (hb : b ≤ c)
    (hr : ρ (Fintype.card V) ≤ c) (hi : i ≠ j) (hn : 2 < Fintype.card V) :
    ‖⟪outside {i,j},op (cutTop H v a) (ket i)⟫_ℂ‖ ≤ 80*c^2 := by
  have he : ‖outside {i,j} - v‖ ≤ 8*c := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (initial V) _).trans ?_
    rw [norm_sub_rev (initial V) v]
    linarith [h.close,deleted_close hi hn]
  have hp := h.levels.1.trans hb
  have hu : ‖op (cutTop H v a) (ket i)‖ ≤ 10*c := by
    have hw := h.cut (ket i)
    rw [ket_norm,mul_one] at hw
    linarith
  have hz : ⟪v,op (cutTop H v a) (ket i)⟫_ℂ = 0 := by
    rw [← test_hermitian (cut_hermitian h.1.1 _ _),h.2.1.cut_zero,inner_zero_left]
  have hx := norm_inner_le_norm (𝕜 := ℂ) (outside {i,j} - v) (op (cutTop H v a) (ket i))
  rw [inner_sub_left,hz,sub_zero] at hx
  exact hx.trans ((mul_le_mul he hu (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
