/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Adequate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous control of ports on the sampled network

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

/-- Enlarging the error tolerance preserves the operator estimate. -/
theorem NearProjector.weaken (h : NearProjector H s b) (he : b ≤ a) :
    NearProjector H s a :=
  ⟨h.1,h.2.1,h.2.2.1.trans he,fun x => (h.2.2.2 x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

/-- The uniform input has mean energy within the squared error budget. -/
theorem Tested.central (h : Tested p G) (hn : 0 < Fintype.card V)
    (hd : 0 < scale (Fintype.card V) p) :
    ‖⟪initial V,op (free p G) (initial V)⟫_ℂ - 1‖ ≤ sizeError (Fintype.card V) p ^ 2 := by
  rw [mean_entry G hn hd,sub_right_comm,add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),← rho_sq,sizeError]
  nlinarith [h.2,mul_nonneg (rho_pos hn).le (spread_nonneg (Fintype.card V) p),
    sq_nonneg (spread (Fintype.card V) p)]

/-- The controls are available on the same graph for every choice of
two or three sites. -/
theorem HighDegree.adequate {f : ℕ → unitInterval} (h : HighDegree f) :
    Whp f (fun n G => Adequate G (scale n (f n)) (sizeError n (f n))) := by
  apply h.tested.mono
  filter_upwards [h.1,depth_eventually,eventually_gt_atTop 0,
    h.size_limit.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hd hk hn hu
  intro G hg
  have he : Fintype.card (Fin n) = n := Fintype.card_fin n
  have ht : 0 < Fintype.card (Fin n) := by rwa [he]
  have hv : 0 < depth (Fintype.card (Fin n)) := by rwa [he]
  have hx : 0 < scale (Fintype.card (Fin n)) (f n) := by rwa [he]
  refine ⟨hd,by rw [he]; exact rho_le_size _ _,?_,?_,?_⟩
  · simpa only [free,he] using (hg.1.projector ht hv hx).weaken (radius_le ht _)
  · simpa only [free,he] using hg.central ht hx
  intro i
  simpa only [he] using hg.vertices ht hv hx (by rwa [he]) i

/-- Mean action on a site is within b² of the target amplitude. -/
theorem Adequate.entry (h : Adequate G d b) (i : V) :
    ‖op (scaledGraph G d) (initial V) i - (ρ (Fintype.card V):ℂ)‖ ≤ b^2 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have he : |valence G i/d-1| ≤ b := by
    rw [div_sub_one h.1.ne',abs_div,abs_of_pos h.1,div_le_iff₀ h.1]
    exact (h.2.2.2.2 i).1
  rw [uniform_action,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← sub_one_mul,abs_mul,abs_of_pos (rho_pos hn),sq]
  exact mul_le_mul he h.2.1 (rho_pos hn).le h.2.2.1.2.2.1

/-- A coarser first-order estimate measured in the original amplitude. -/
theorem Adequate.entry_size (h : Adequate G d b) (i : V) :
    ‖op (scaledGraph G d) (initial V) i‖ ≤ 2*b := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have he := h.2.2.2.2 i
  have hp : 0 ≤ valence G i := by unfold valence; positivity
  rw [uniform_action,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_nonneg hp h.1.le) (rho_pos hn).le)]
  exact mul_le_mul ((div_le_iff₀ h.1).mpr he.2.2.1) h.2.1 (rho_pos hn).le (by norm_num)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
