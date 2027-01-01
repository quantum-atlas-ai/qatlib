/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# With high probability under the actual graph law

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

/-- The asymptotic meaning of "almost surely" used in the article,
with a separate finite measure for each graph order. -/
def Whp (f : ℕ → unitInterval) (P : ∀ n, SimpleGraph (Fin n) → Prop) :=
  Tendsto (fun n => chance (f n) {G | P n G}) atTop (𝓝 1)

variable {P Q : ∀ n, SimpleGraph (Fin n) → Prop}

/-- High probability is equivalent to vanishing failure probability. -/
theorem whp_iff : Whp f P ↔
    Tendsto (fun n => chance (f n) {G | ¬ P n G}) atTop (𝓝 0) := by
  have hc : ∀ n, chance (f n) {G | ¬ P n G} = 1 - chance (f n) {G | P n G} :=
    fun n => probReal_compl_eq_one_sub (μ := binomialRandom (Fin n) (f n))
      (graph_measurable {G | P n G})
  unfold Whp
  simp_rw [hc]
  constructor
  · intro h
    simpa using h.const_sub 1
  intro h
  simpa only [sub_sub_cancel,sub_zero] using h.const_sub 1

/-- An eventually valid deterministic implication transports a high
probability event without changing the distribution. -/
theorem Whp.mono (h : Whp f P) (he : ∀ᶠ n in atTop, ∀ G, P n G → Q n G) : Whp f Q := by
  rw [whp_iff] at h ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [he] with n hn
  exact measureReal_mono fun G hG hP => hG (hn G hP)

/-- Intersection on the same graph sample. -/
theorem Whp.both (h : Whp f P) (g : Whp f Q) :
    Whp f (fun n G => P n G ∧ Q n G) := by
  rw [whp_iff] at h g ⊢
  have ht := h.add g
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  refine Eventually.of_forall fun n => ?_
  refine (measureReal_mono (μ := binomialRandom (Fin n) (f n)) ?_).trans
    (measureReal_union_le {G | ¬ P n G} {G | ¬ Q n G})
  intro G hG
  by_cases hp : P n G
  · exact Or.inr fun hq => hG ⟨hp,hq⟩
  exact Or.inl hp

/-- The joint trace and coordinate event holds with probability tending
to one for every sequence above the logarithmic degree scale. -/
theorem HighDegree.typical (h : HighDegree f) :
    Whp f (fun n G => Typical (f n) (depth n) G) := by
  rw [whp_iff]
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ tail_limit
  filter_upwards [depth_eventually,h.room] with n hk hd
  simpa only [Fintype.card_fin] using
    atypical (Fin n) (f n) hk (by simpa only [Fintype.card_fin] using hd)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
