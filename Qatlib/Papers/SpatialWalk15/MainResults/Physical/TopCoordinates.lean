/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous relative estimates on the principal vector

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

/-- The principal value and its phase-fixed overlap are close. -/
theorem Aligned.mismatch (h : Aligned H s v a t b) : |a-t| ≤ b := by
  obtain ⟨_,ha,_,ht,_⟩ := h.levels
  have he := h.1.match_level h.2.1
  rwa [h.2.2.1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t),
    abs_of_pos (by linarith : 0 < a)] at he

/-- The principal-vector equation, including the 1/n diagonal correction. -/
theorem Aligned.expand (h : Aligned (free p G) (initial V) v a t b)
    (hd : 0 < scale (Fintype.card V) p) :
    ((a+1/(Fintype.card V:ℝ):ℝ):ℂ) • v = (t:ℂ) • initial V + op (perturb p G) v := by
  have he := h.2.1.2.2.1
  rw [free_action G hd,h.2.2.1] at he
  rw [Complex.ofReal_add,add_smul,← he,sub_add_cancel]

/-- An entrywise bound for every vertex, including a vertex chosen
after seeing the graph. -/
theorem Aligned.pointwise (h : Aligned (free p G) (initial V) v a t
    (radius (Fintype.card V) p))
    (hg : Typical p (depth (Fintype.card V)) G)
    (hk : 0 < depth (Fintype.card V)) (hd : 0 < scale (Fintype.card V) p)
    (hl : spread (Fintype.card V) p ≤ 1/8) (i : V) :
    ‖v i - (ρ (Fintype.card V):ℂ)‖ ≤ 20*radius (Fintype.card V) p*ρ (Fintype.card V) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨_,ha,_,ht,ht'⟩ := h.levels
  have hs := spread_nonneg (Fintype.card V) p
  have hr := rho_pos hn
  have he := h.expand hd
  have hp : 0 ≤ 1/(Fintype.card V:ℝ) := by positivity
  have ha' : 1/2 ≤ a+1/(Fintype.card V:ℝ) := by linarith
  have hu := first_image hn hk hs hl ha' (abs_le.mpr ⟨by linarith,ht'⟩)
    h.2.1.2.1 he (hg.normalized hk hd) i (fun _ => hg.coordinates hd i)
  have hm : |a+1/(Fintype.card V:ℝ)-t| ≤ 2*radius (Fintype.card V) p := by
    have ht₁ := abs_le.mp h.mismatch
    unfold radius at ht₁ ⊢
    rw [abs_le]
    constructor <;> linarith
  rw [← initial_at i]
  refine relative_error i ha' ?_ he hm ?_
  · rw [initial_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine hu.trans ?_
  unfold radius
  exact mul_le_mul_of_nonneg_right (by linarith) hr.le

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
