/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two lowest eigenstates throughout the dense range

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

/-- Finite bound for the original graph, including the diagonal
energy correction. The plus combination belongs to the lower level. -/
theorem Tested.resolved (h : Tested p G) (hk : 0 < depth (Fintype.card V))
    (hd : 0 < scale (Fintype.card V) p) (i : V)
    (ha : ρ (Fintype.card V) ≤ 1/16) (hs : spread (Fintype.card V) p ≤ 1/8)
    (hb : trialDistance (Fintype.card V) p ≤ 1/2)
    (he : relativeResidual (Fintype.card V) p ≤ 1/4) :
    Resolved (graphWalk G i (1/scale (Fintype.card V) p))
      (printedState i 1) (printedState i (-1)) (1/(Fintype.card V:ℝ)-1)
      (ρ (Fintype.card V)) (trialDistance (Fintype.card V) p)
      (relativeResidual (Fintype.card V) p) := by
  have : Nonempty V := ⟨i⟩
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hu : ρ (Fintype.card V) < 1 := by linarith
  have h₁ := h.modes hk hd hu i (σ := 1) abs_one
  have h₂ := h.modes hk hd hu i (σ := -1) (by norm_num)
  rw [neg_one_mul] at h₁
  rw [neg_neg,one_mul] at h₂
  have hh := pair_hermitian (perturb_hermitian p G) (initial V) (ket i)
  have hc := band_card (initial_norm hn) (ket_norm i)
    (fun x => (h.1.normalized hk hd x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) hh
  exact resolve_pair hh (graph_frame G i hd) hc h₁ h₂ (rho_pos hn) ha hb he

/-- Norm and relative residual errors both go to zero with graph order. -/
theorem DenseRange.mode_limits {f : ℕ → unitInterval} (h : DenseRange f) :
    Tendsto (fun n => trialDistance n (f n)) atTop (𝓝 0) ∧
    Tendsto (fun n => relativeResidual n (f n)) atTop (𝓝 0) := by
  constructor
  · unfold trialDistance
    simpa using (h.high.vanish.const_mul 2).add (rho_limit.const_mul 2)
  unfold relativeResidual
  simpa using ((h.high.vanish.const_mul 3).add h.second).const_mul 2

/-- Formula (3) with a full eigenbasis, the correct order of its
bottom pair, and a uniform separation of all other levels. -/
theorem dense_spectrum {f : ℕ → unitInterval} (h : DenseRange f) :
    ∃ b e : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ i : Fin n,
        Resolved (graphWalk G i (1/((n:ℝ)*(f n:ℝ)))) (printedState i 1) (printedState i (-1))
          (1/(n:ℝ)-1) (ρ n) (b n) (e n)) := by
  obtain ⟨hb,he⟩ := h.mode_limits
  refine ⟨_,_,hb,he,h.high.tested.mono ?_⟩
  filter_upwards [depth_eventually,h.1,rho_limit.eventually_le_const (by norm_num : (0:ℝ)<1/16),
    h.high.vanish.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    hb.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    he.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n hk hd ha hs hu hv
  intro G hg i
  simpa only [Fintype.card_fin,scale] using hg.resolved
    (by simpa) (by simpa) i (by simpa using ha) (by simpa using hs)
    (by simpa using hu) (by simpa using hv)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
