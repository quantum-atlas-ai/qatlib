/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure at the printed sparse controls, including conditional sampling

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
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- Fixed sender and receiver are nonadjacent and have small transfer
probability for every waiting time, with probability tending to one. -/
theorem transfer_failure (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m in atTop, ∀ i j : Site m, i ≠ j →
      1-δ ≤ chance (density m) {G : Sample m | ¬ G.Adj i j ∧
        ∀ r : ℝ, transmit G i j (scale (order m) (density m)) r < ε} := by
  have ht : Tendsto (fun m => leakage m^2) atTop (𝓝 0) := by simpa using leakage_limit.pow 2
  filter_upwards [eventually_ge_atTop 4,communication_limit.1.eventually_le_const hd,
    ht.eventually (gt_mem_nhds he)] with m hm hs hu
  intro i j hij
  refine success_on ((pair_event hm hij).trans hs) ?_
  rintro G ⟨⟨v,a,t,hv⟩,hg⟩
  rw [scale_eq hv.1]
  exact ⟨hg.1.2.1,fun r => (hv.transfer hg r).trans_lt hu⟩

/-- The two-site failure persists when sampling is explicitly
conditioned on the absence of the edge between the endpoints. -/
theorem transfer_conditioned (he : 0 < ε) (hd : 0 < δ) (hl : δ < 1) :
    ∀ᶠ m in atTop, ∀ i j : Site m, i ≠ j →
      1-δ ≤ chance (density m) {G : Sample m | ¬ G.Adj i j ∧
        ∀ r : ℝ, transmit G i j (scale (order m) (density m)) r < ε} /
        chance (density m) {G : Sample m | ¬ G.Adj i j} := by
  filter_upwards [transfer_failure he hd] with m hm
  exact fun i j h => condition_lower (hm i j h) (by linarith)

/-- Pairwise absence of edges in the three-site protocol. -/
def IndependentSites (G : Sample m) (l i j : Site m) :=
  ¬ G.Adj l i ∧ ¬ G.Adj l j ∧ ¬ G.Adj i j

/-- Keeping 1/(np) on the other edges and tuning Charlie's couplings
to √2/D_C does not recover the dense limit here. -/
theorem bell_failure (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m in atTop, ∀ l i j : Site m, l ≠ i → l ≠ j → i ≠ j →
      1-δ ≤ chance (density m) {G : Sample m | IndependentSites G l i j ∧
        0 < valence G l ∧ ∀ r : ℝ, bellHit G l i j (scale (order m) (density m)) r < ε} := by
  have ht : Tendsto (fun m => (2*leakage m)^2) atTop (𝓝 0) := by
    simpa using (leakage_limit.const_mul 2).pow 2
  filter_upwards [eventually_gt_atTop 0,communication_limit.2.eventually_le_const hd,
    ht.eventually (gt_mem_nhds he)] with m hm hs hu
  intro l i j hl hr hf
  refine success_on ((triple_event hm hl hr hf).trans hs) ?_
  rintro G ⟨⟨v,a,t,hv⟩,hg⟩
  rw [scale_eq hv.1]
  have hp : 0 < valence G l := by linarith [(hv.degree_interval l).1,degree_pos hm]
  exact ⟨⟨hg.1.1.2.1,hg.1.2.1.2.1,hg.1.2.2.2.1⟩,hp,fun r => (hv.bell hg r).trans_lt hu⟩

/-- Conditioning on the three nonadjacencies leaves the obstruction
intact, with well-defined couplings on the event. -/
theorem bell_conditioned (he : 0 < ε) (hd : 0 < δ) (hl : δ < 1) :
    ∀ᶠ m in atTop, ∀ l i j : Site m, l ≠ i → l ≠ j → i ≠ j →
      1-δ ≤ chance (density m) {G : Sample m | IndependentSites G l i j ∧
        0 < valence G l ∧ ∀ r : ℝ, bellHit G l i j (scale (order m) (density m)) r < ε} /
        chance (density m) {G : Sample m | IndependentSites G l i j} := by
  filter_upwards [bell_failure he hd] with m hm
  exact fun l i j hs ht hv => condition_lower (hm l i j hs ht hv) (by linarith)

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
