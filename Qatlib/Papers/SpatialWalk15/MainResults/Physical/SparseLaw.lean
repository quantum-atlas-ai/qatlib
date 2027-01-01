/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual law along sparse orders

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

variable {m n k : ℕ} {a b c d t x ε : ℝ}

/-- Vertex type at the sparse order. -/
abbrev Site (m : ℕ) := Fin (order m)

/-- A labelled sample on that vertex type. -/
abbrev Sample (m : ℕ) := SimpleGraph (Site m)

/-- High probability along the specified sequence of independent-edge
laws, formulated via the probability of failure. -/
def Likely (P : ∀ m, Sample m → Prop) :=
  Tendsto (fun m => chance (density m) {G | ¬ P m G}) atTop (𝓝 0)

variable {P Q : ∀ m, Sample m → Prop}

/-- Direct probability-tending-to-one version of a sparse result. -/
theorem Likely.probability (h : Likely P) :
    Tendsto (fun m => chance (density m) {G | P m G}) atTop (𝓝 1) := by
  have he : ∀ m, chance (density m) {G | P m G} =
      1 - chance (density m) {G | ¬ P m G} := by
    intro m
    have ht := probReal_compl_eq_one_sub (μ := binomialRandom (Site m) (density m))
      (graph_measurable {G | P m G})
    change chance (density m) {G | ¬ P m G} = 1-chance (density m) {G | P m G} at ht
    rw [ht,sub_sub_cancel]
  simp_rw [he]
  unfold Likely at h
  simpa only [sub_zero] using h.const_sub 1

/-- Deterministic implications can be used on the tail. -/
theorem Likely.mono (h : Likely P) (he : ∀ᶠ m in atTop, ∀ G, P m G → Q m G) :
    Likely Q := by
  unfold Likely at h ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [he] with m hm
  exact measureReal_mono fun G hG hp => hG (hm G hp)

/-- Two estimates for the same draw can be imposed simultaneously. -/
theorem Likely.both (h : Likely P) (g : Likely Q) :
    Likely (fun m G => P m G ∧ Q m G) := by
  unfold Likely at h g ⊢
  have ht := h.add g
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  refine Eventually.of_forall fun m => ?_
  refine (measureReal_mono (μ := binomialRandom (Site m) (density m)) ?_).trans
    (measureReal_union_le {G | ¬ P m G} {G | ¬ Q m G})
  intro G hG
  by_cases hp : P m G
  · exact Or.inr fun hq => hG ⟨hp,hq⟩
  exact Or.inl hp

/-- An eventual numerical failure bound suffices. -/
theorem likely_of_bound {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ m in atTop, chance (density m) {G | ¬ P m G} ≤ e m) : Likely P :=
  squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) h he

/-- The single event controlling both the spectral norm and all
principal coordinates holds on the sparse sequence. -/
theorem typical : Likely (fun m G => Typical (density m) (depth (order m)) G) := by
  apply likely_of_bound (tail_limit.comp order_limit)
  filter_upwards [room,order_limit.eventually depth_eventually] with m hd hk
  simpa only [Site,Fintype.card_fin,Function.comp_apply] using
    atypical (Site m) (density m) hk (by simpa only [Site,Fintype.card_fin] using hd)

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
