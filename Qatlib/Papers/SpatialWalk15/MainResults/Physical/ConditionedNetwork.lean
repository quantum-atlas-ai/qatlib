/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ConditionalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer versus equation 5 on the same conditioned samples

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
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

variable {δ : ℝ}

/-- At the transfer peak, on a graph conditioned on a missing edge,
the physical transfer tends to one and the equation-50 reading of the
primed walk tends to zero. The pair is arbitrary before sampling. -/
theorem transfer_comparison (h : DenseRange f) (hb : AwayFromOne f b)
    (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i j : Fin n, i ≠ j →
      1-δ ≤ chance (f n) {G : SimpleGraph (Fin n) | ¬ G.Adj i j ∧
        1-ε < transmit G i j (scale n (f n)) (transferTime n) ∧
        ∃ v a, Principal (free (f n) G) v a ∧
          ‖walk (primedWalk (free (f n) G) v a i j) (transferTime n) (ket i) j‖^2 < ε} /
      chance (f n) {G : SimpleGraph (Fin n) | ¬ G.Adj i j} := by
  obtain ⟨e,he₁,hp⟩ := dense_peaks h
  obtain ⟨g,he₂,hq⟩ := equation_five h 4
  filter_upwards [hb.2,he₁.eventually (gt_mem_nhds he),he₂.eventually (gt_mem_nhds he),
    (hp.both hq).condition hd hb.1] with n hn hx hy hu
  intro i j hi
  apply hu
  · rw [eligible_pair _ hi]
    exact hn
  rintro G ⟨⟨hs,_⟩,v,a,hv,hw⟩ hf
  refine ⟨?_,v,a,hv,(hw i j hi hf _ (by unfold transferTime; positivity)
    (transfer_time_le n)).trans_lt hy⟩
  have ht := (abs_le.mp (hs i j hi hf)).1
  linarith

/-- Conditioned on pairwise nonadjacency, Charlie has positive degree
and produces the Bell target at the stated clock with high probability. -/
theorem conditioned_bell (h : DenseRange f) (hb : AwayFromOne f b)
    (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ l i j : Fin n, l ≠ i → l ≠ j → i ≠ j →
      1-δ ≤ chance (f n) {G : SimpleGraph (Fin n) | Triple G l i j ∧
        0 < valence G l ∧ 1-ε < bellHit G l i j (scale n (f n)) (searchTime n)} /
      chance (f n) {G : SimpleGraph (Fin n) | Triple G l i j} := by
  obtain ⟨e,he₁,hp⟩ := dense_peaks h
  filter_upwards [hb.2,he₁.eventually (gt_mem_nhds he),
    (hp.both h.high.adequate).condition hd (pow_pos hb.1 3)] with n hn hx hu
  intro l i j hl hr hi
  apply hu
  · rw [eligible_triple _ hl hr hi]
    exact pow_le_pow_left₀ hb.1.le hn _
  rintro G ⟨⟨_,hs⟩,hg⟩ hf
  refine ⟨(half_pos hg.1).trans_le (hg.2.2.2.2 l).2.1,?_⟩
  have ht := (abs_le.mp (hs l i j hf)).1
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
