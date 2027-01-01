/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AbsentEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform high probability under protocol conditioning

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

open ProbabilityTheory

omit [DecidableEq V] in
/-- A good event remains likely after conditioning if its exceptional
probability is small relative to the conditioning mass. -/
theorem conditional_good {P E Q : SimpleGraph V → Prop}
    (hm : 0 < chance p {G | E G})
    (hf : chance p {G | ¬ P G} ≤ δ * chance p {G | E G})
    (hi : ∀ G, P G → E G → Q G) :
    1-δ ≤ chance p {G | E G ∧ Q G} / chance p {G | E G} := by
  have hu : {G | E G} ⊆ {G | E G ∧ Q G} ∪ {G | ¬ P G} := by
    intro G hG
    by_cases hp : P G
    · exact Or.inl ⟨hG,hi G hp hG⟩
    exact Or.inr hp
  have he : chance p {G | E G} ≤ chance p {G | E G ∧ Q G} + chance p {G | ¬ P G} :=
    (measureReal_mono (μ := binomialRandom V p) hu).trans (measureReal_union_le _ _)
  rw [le_div_iff₀ hm]
  linarith

/-- The same high probability estimate transfers to every conditioning
event whose probability is uniformly bounded below. -/
theorem Whp.condition {f : ℕ → unitInterval} {P : ∀ n, SimpleGraph (Fin n) → Prop}
    (h : Whp f P) (hd : 0 < δ) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ E Q : SimpleGraph (Fin n) → Prop,
      b ≤ chance (f n) {G | E G} → (∀ G, P n G → E G → Q G) →
      1-δ ≤ chance (f n) {G | E G ∧ Q G} / chance (f n) {G | E G} := by
  filter_upwards [(whp_iff.mp h).eventually_le_const (mul_pos hd hb)] with n hn
  intro E Q he hq
  exact conditional_good (hb.trans_le he) (hn.trans (mul_le_mul_of_nonneg_left he hd.le)) hq

/-- A common bound on p keeps the eligibility probability uniformly
positive for both protocols. -/
def AwayFromOne (f : ℕ → unitInterval) (b : ℝ) :=
  0 < b ∧ ∀ᶠ n in atTop, b ≤ 1-(f n:ℝ)

/-- Every fixed probability strictly between zero and one meets both
the dense hypothesis and this non-vacuity condition. -/
theorem fixed_density (p : unitInterval) (hp : 0 < (p:ℝ)) (hl : (p:ℝ) < 1) :
    DenseRange (fun _ => p) ∧ AwayFromOne (fun _ => p) (1-(p:ℝ)) :=
  ⟨constant_dense p hp,sub_pos.mpr hl,Eventually.of_forall fun _ => le_rfl⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
