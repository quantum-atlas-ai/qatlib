/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutCoupling
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A trapped sender for the primed adjacency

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

/-- The deleted-site potential plus the central projector has the
sender as a unit eigenvector. -/
theorem deleted_site (hi : i ≠ j) :
    op (ends i j + target (outside {i,j})) (ket i) = ket i := by
  have hu : ⟪outside {i,j},ket i⟫_ℂ = 0 := by
    rw [← inner_conj_symm,read_ket,outside_zero (by simp),map_zero]
  rw [map_add,_root_.add_apply,ends_site hi,apply_target,hu,zero_smul,add_zero]

/-- The weighted part returning to any of the three resonant directions
is quadratic on the first correction. -/
theorem Aligned.cut_return (h : Aligned H (initial V) v a q b) (hb : b ≤ c)
    (hr : ρ (Fintype.card V) ≤ c) (hi : i ≠ j) (hn : 2 < Fintype.card V)
    (hz : H i i = 0) (he : H j i = 0) :
    ‖op (ends i j + target (outside {i,j})) (op (cutTop H v a) (ket i))‖ ≤ 180*c^2 := by
  have ho : 0 < ({i,j} : Finset V)ᶜ.card := by
    simp [Finset.card_compl,hi]
    omega
  have h₁ := h.cut_sites hb hr hz
  have h₂ := h.cut_sites hb hr he
  rw [read_ket] at h₁ h₂
  rw [map_add,_root_.add_apply,ends_action,apply_target]
  refine (norm_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_smul,norm_smul,norm_smul,ket_norm,ket_norm,outside_norm ho]
  linarith [h.cut_center hb hr hi hn]

/-- Exact residual in the one-step corrected trial vector. -/
theorem trapped_residual (hs : op A s = s) :
    op (-(H+A)) (trial H s) - (((-1:ℝ):ℂ) • trial H s) =
      -(op H (op H s) + op A (op H s)) := by
  rw [map_neg,map_add,_root_.neg_apply,_root_.add_apply,trial,map_add,map_add,hs,
    Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
  abel

/-- The corrected sender has residual of second order in the whole
primed Hamiltonian. -/
theorem Aligned.cut_test (h : Aligned H (initial V) v a q b) (hb : b ≤ c)
    (hr : ρ (Fintype.card V) ≤ c) (hi : i ≠ j) (hn : 2 < Fintype.card V)
    (hz : H i i = 0) (he : H j i = 0) :
    let x := trial (cutTop H v a) (ket i)
    ‖op (primedWalk H v a i j) x - (((-1:ℝ):ℂ) • x)‖ ≤ 280*c^2 := by
  dsimp only [primedWalk]
  rw [trapped_residual (deleted_site hi),norm_neg]
  have hu := h.cut (ket i)
  rw [ket_norm,mul_one] at hu
  have hp := h.levels.1
  have he' := (h.cut (op (cutTop H v a) (ket i))).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add he' (h.cut_return hb hr hi hn hz he)).trans ?_)
  nlinarith [sq_le_sq₀ hp (hp.trans hb) |>.mpr hb]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
