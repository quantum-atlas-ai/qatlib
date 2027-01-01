/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ThreePorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-graph action on the Bell input and output ports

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

variable {l i j : V}

/-- Exact action on the prepared state at Charlie, including the
factor √2 that compensates the symmetric receiver. -/
theorem Adequate.center_value (h : Adequate G d b) (l : V) :
    op (tunedStar G l d) (initial V) l = (bellRate (Fintype.card V):ℂ) := by
  have hd := h.1
  have hv : 0 < valence G l := by linarith [(h.2.2.2.2 l).2.1]
  rw [← read_ket l,← test_hermitian (star_hermitian G l d),charlie_column G l hd,
    inner_smul_left,Complex.conj_ofReal,test_hermitian (scaled_hermitian G d),
    read_ket,uniform_action,← Complex.ofReal_mul,boost,bellRate]
  congr 1
  field_simp

/-- At nonneighbors the change to Charlie does not alter the input
matrix element at all. -/
theorem star_nonadjacent (hd : 0 < d) (hi : l ≠ i) (he : ¬ G.Adj l i) :
    op (tunedStar G l d) (initial V) i = op (scaledGraph G d) (initial V) i := by
  rw [← read_ket i,← test_hermitian (star_hermitian G l d),receiver_column hd hi.symm he,
    test_hermitian (scaled_hermitian G d),read_ket]

omit [Fintype V] in
/-- The symmetric receiver at the nominal coupling is precisely the
sum of two individual uniform amplitudes. -/
theorem bell_scale (n : ℕ) (i j : V) :
    (bellRate n:ℂ) • bell i j = (ρ n:ℂ) • (ket i + ket j) := by
  have ht : bellRate n*ρ 2 = ρ n := by
    have he : ρ 2 = (Real.sqrt 2)⁻¹ := by norm_num [ρ]
    rw [bellRate,mul_right_comm,he,mul_inv_cancel₀ (by positivity),one_mul]
  rw [bell,signedPair,Complex.ofReal_one,one_smul,← mul_smul,← Complex.ofReal_mul,ht]

/-- The combined endpoint coupling error is exactly the two original
receiver errors. -/
theorem Adequate.three_coupling (h : Adequate G d b) (ht : Triple G l i j) :
    ‖op (threeSites l i j) (op (tunedStar G l d) (initial V)) -
        (bellRate (Fintype.card V):ℂ) • (ket l + bell i j)‖ ≤ 2*b^2 := by
  rw [three_action,h.center_value,star_nonadjacent h.1 ht.1 ht.2.2.2.1,
    star_nonadjacent h.1 ht.2.1 ht.2.2.2.2.1,smul_add,bell_scale,add_assoc,
    add_sub_add_left_eq_sub,← ends_action]
  exact h.both_ends i j

/-- Charlie's single-site input and the symmetric receiver satisfy the
same transfer criterion as the two-endpoint system. -/
theorem Adequate.entangle (h : Adequate G d b) (ht : Triple G l i j) :
    Network (tunedStar G l d) (threeSites l i j) (initial V) (ket l) (bell i j)
      (bellRate (Fintype.card V)) (10*b) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨l⟩
  have hs := star_support G l h.1
  have hp := rho_pos hn
  have hb := hp.trans_le h.2.1
  refine ⟨h.star_near l,three_hermitian _ _ _,ht.port hs (by linarith [h.2.1]),?_,?_,?_,?_,
    h.star_mean l,?_⟩
  · apply bell_port ht.2.2.1 _ _ hb.le
    · rw [three_rotate]
      exact ht.cycle.port hs h.2.1
    rw [three_rotate,three_rotate i j l]
    exact ht.cycle.cycle.port hs h.2.1
  · rw [bell,signedPair,inner_smul_right,inner_add_right,inner_smul_right,ket_off ht.1,
      ket_off ht.2.1,mul_zero,add_zero,mul_zero]
  · rw [bellRate,abs_of_nonneg (by positivity)]
    have hu : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    nlinarith [h.2.1]
  · linarith [three_initial l i j,h.2.1]
  nlinarith [h.three_coupling ht]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
