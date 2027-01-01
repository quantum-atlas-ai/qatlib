/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ByTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same stopping time on the same sampled graph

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

/-- Clock independent of the order of the edges, graph, and marked vertex. -/
def searchTime (n : ℕ) := Real.pi/2*Real.sqrt n

/-- Finite error in the uniform-in-mark lower bound. -/
def deficit (n : ℕ) (p : unitInterval) := 578*ρ n + 2428*radius n p

/-- Graph-specific probability estimate from the actual uniform state.
The rate is quantified after the choice of mark. -/
theorem UniformTop.tuned (h : UniformTop p G v a t)
    (hd : 0 < scale (Fintype.card V) p) (hu : ρ (Fintype.card V) ≤ 1/4)
    (hb : radius (Fintype.card V) p ≤ 1/40) (i : V) :
    ∃ γ : ℝ, 0 < γ ∧ |scale (Fintype.card V) p * γ - 1| ≤ 42*radius (Fintype.card V) p ∧
      1-deficit (Fintype.card V) p ≤ hit G i γ (searchTime (Fintype.card V)) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hg := h.1.gap hb
  have ht : 0 ≤ searchTime (Fintype.card V) := by unfold searchTime; positivity
  obtain ⟨r,hr,he,hs⟩ := hg.pulse (ket_norm i) (by linarith)
    (rho_pos hn) hu (by linarith) (h.entry i) ht (rho_clock hn)
  have ha := h.1.levels.2.1
  have hp : 0 < a := by linarith
  have hr' : 0 < r := by linarith
  have hv := search_change hg.hermitian hg.unit (initial_norm hn) (ket_norm i)
    h.1.close r (searchTime (Fintype.card V)) (-1)
  rw [byTop_hit] at hv
  refine ⟨(r/a)/scale (Fintype.card V) p,by positivity,
    rate_distance ha h.1.2.2.2.1 hd (by linarith),?_⟩
  unfold deficit
  linarith [(abs_le.mp hv).1,hs (-1) (by norm_num)]

/-- The finite loss vanishes in the high-degree regime. -/
theorem HighDegree.deficit_limit {f : ℕ → unitInterval} (h : HighDegree f) :
    Tendsto (fun n => deficit n (f n)) atTop (𝓝 0) := by
  unfold deficit
  simpa only [mul_zero,add_zero] using
    (rho_limit.const_mul 578).add (h.radius_limit.const_mul 2428)

/-- For all marked vertices at once there exists a calibrated rate
achieving success tending to one at the same time π√n/2. The statement
does not interchange the vertex and rate quantifiers. -/
theorem tuned_search {f : ℕ → unitInterval} (h : PaperRange f) :
    ∃ e s : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto s atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ i : Fin n, ∃ γ : ℝ, 0 < γ ∧
        |(n:ℝ)*(f n:ℝ)*γ - 1| ≤ e n ∧ 1-s n ≤ hit G i γ (Real.pi/2*Real.sqrt n)) := by
  refine ⟨fun n => 42*radius n (f n),fun n => deficit n (f n),?_,h.high.deficit_limit,?_⟩
  · simpa using h.high.radius_limit.const_mul 42
  apply h.high.profile.mono
  filter_upwards [h.high.1,rho_limit.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    h.high.radius_limit.eventually_le_const (by norm_num : (0:ℝ)<1/40)] with n hd hu hb
  rintro G ⟨v,a,t,hv⟩ i
  have he := hv.tuned (by simpa using hd) (by simpa using hu) (by simpa using hb) i
  simpa only [Fintype.card_fin,searchTime,scale] using he

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
