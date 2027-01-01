/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Predetermined
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A target fixed before sampling the random graph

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


/-- At an invariant graph-dependent rate, success at some time is
equivariant even when that time is not fixed before sampling. -/
theorem reachable_relabel {γ : Sample m → ℝ} (h : RateInvariant γ)
    (e : Equiv.Perm (Site m)) (G : Sample m) (i : Site m) :
    reachable G (γ G) i ↔ reachable (relabel e G) (γ (relabel e G)) (e i) := by
  simp only [reachable,h e G,hit_relabel]

/-- The event of passing the probability envelope at a predetermined
vertex has small mass. The conclusion is uniform in the label and the
choice of any relabeling-invariant rate functional. -/
theorem fixed_envelope (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i : Site m, ∀ γ : Sample m → ℝ, RateInvariant γ →
      chance (density m) {G | reachable G (γ G) i} ≤ ε := by
  have hh := few_reachable (half_pos he)
  unfold Likely at hh
  filter_upwards [hh.eventually_le_const (half_pos he)] with m hm
  intro i γ hγ
  have hu := exchange_bound (density m) (fun G i => reachable G (γ G) i)
    (reachable_relabel hγ)
    (fun G => ∀ x, tally (reachable G x) < ε/2*order m) (half_pos he).le
    (fun G hg => by simpa only [Site,Fintype.card_fin] using (hg (γ G)).le) i
  exact hu.trans (by linarith)

/-- Uniform high-probability failure at each preselected vertex for
every relabeling-invariant rate, with completely unrestricted stopping
time. Parameters ε and δ are respectively the success threshold and
the tolerated probability of passing it. -/
theorem predetermined_failure (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m in atTop, ∀ i : Site m, ∀ γ : Sample m → ℝ, RateInvariant γ →
      chance (density m) {G | ∃ t : ℝ, ε ≤ hit G i (γ G) t} ≤ δ := by
  filter_upwards [fixed_envelope hd,envelope_limit.eventually (gt_mem_nhds he)]
    with m hm hs
  intro i γ hγ
  refine le_trans ?_ (hm i γ hγ)
  refine measureReal_mono ?_
  rintro G ⟨r,hr⟩
  exact ⟨r,hs.trans_le hr⟩

/-- A counterfamily to a universal fixed γ=1/(np) guarantee at the
printed threshold. The probability uses exactly independent unordered
edges; the event allows all real times at every specified mark. -/
theorem reciprocal_np_failure (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m in atTop,
      Real.log (order m)^(3/2:ℝ)/(order m:ℝ) ≤ (density m:ℝ) ∧
      ∀ i : Site m, chance (density m) {G : Sample m |
        ∃ t : ℝ, ε ≤ hit G i (1/((order m:ℝ)*(density m:ℝ))) t} ≤ δ := by
  filter_upwards [paper_range,predetermined_failure he hd] with m hm hf
  exact ⟨hm,fun i => hf i _ (constant_rate _)⟩

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
