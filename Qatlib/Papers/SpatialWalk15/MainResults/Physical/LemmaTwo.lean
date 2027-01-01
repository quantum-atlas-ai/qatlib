/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Alignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lemma 2 from the actual binomial random graph law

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

/-- The joint probability estimate implies the deterministic spectral
hypothesis for the scaled adjacency of the sampled graph. -/
theorem Typical.projector (h : Typical p (depth (Fintype.card V)) G)
    (hn : 0 < Fintype.card V) (hk : 0 < depth (Fintype.card V))
    (hd : 0 < scale (Fintype.card V) p) :
    NearProjector (free p G) (initial V) (radius (Fintype.card V) p) :=
  ⟨scaled_hermitian _ _,initial_norm hn,add_nonneg (spread_nonneg _ _) (by positivity),
    h.free_bound hk hd⟩

/-- Principal eigenpair with the overlap phase fixed and explicit
bounds for all other directions. -/
theorem Typical.leading (h : Typical p (depth (Fintype.card V)) G)
    (hn : 0 < Fintype.card V) (hk : 0 < depth (Fintype.card V))
    (hd : 0 < scale (Fintype.card V) p) (hb : radius (Fintype.card V) p ≤ 1/4) :
    ∃ v a t, Aligned (free p G) (initial V) v a t (radius (Fintype.card V) p) := by
  have := Fintype.card_pos_iff.mp hn
  exact (h.projector hn hk hd).choose hb

/-- High probability existence of a phase-fixed top state. -/
theorem HighDegree.aligned {f : ℕ → unitInterval} (h : HighDegree f) :
    Whp f (fun n G => ∃ v a t, Aligned (free (f n) G) (initial (Fin n)) v a t (radius n (f n))) := by
  apply h.typical.mono
  filter_upwards [eventually_gt_atTop 0,depth_eventually,h.1,
    h.radius_limit.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n hn hk hd hb
  intro G hg
  have he : Typical (f n) (depth (Fintype.card (Fin n))) G := by simpa using hg
  simpa using he.leading (by simpa) (by simpa) (by simpa) (by simpa using hb)

/-- Lemma 2, without a postulated concentration or overlap estimate.
The displayed probability is over labelled graphs; the choice of v is
made on the sampled graph and is independent of the marked vertex. -/
theorem lemma_two {f : ℕ → unitInterval} (h : PaperRange f) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      Whp f (fun n G => ∃ v a, ∃ t : ℝ, Principal (free (f n) G) v a ∧
        ⟪v,initial (Fin n)⟫_ℂ = (t:ℂ) ∧ 1-δ n ≤ t ∧ t ≤ 1 ∧ |a-1| ≤ δ n ∧
        ‖v-initial (Fin n)‖ ≤ δ n ∧
        ∀ x, ⟪v,x⟫_ℂ = 0 → ‖op (free (f n) G) x‖ ≤ δ n*‖x‖) := by
  refine ⟨fun n => 5*radius n (f n),?_,?_⟩
  · simpa using h.high.radius_limit.const_mul 5
  apply h.high.aligned.mono
  refine Eventually.of_forall fun n G he => ?_
  obtain ⟨v,a,t,hv⟩ := he
  have hb := hv.levels.1
  refine ⟨v,a,t,hv.2.1,?_,?_,hv.levels.2.2.2.2,?_,?_,fun _ => hv.off⟩
  · rw [← inner_conj_symm,hv.2.2.1,Complex.conj_ofReal]
  · linarith [hv.2.2.2.2.1]
  · linarith [hv.2.2.2.1]
  linarith [hv.close]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
