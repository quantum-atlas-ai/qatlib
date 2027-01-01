/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CheegerLower
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularCriterion
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform spectral separation of the labelled regular sample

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {f g y₀ : V → ℝ}


/-- From the cut estimate to an actual orthonormal diagonalization
at the prescribed uniform top vector. No lower bound on the
least adjacency eigenvalue is assumed. -/
theorem band (hg : UniformDegree G k) (hx : Expands G expansion)
    (hk : 0 < k) (hn : 0 < Fintype.card V) : ConnectedBand G k (limitRatio k) := by
  have hgr := (uniform_iff G k).mp hg
  have ht : op (G.adjMatrix ℂ) (initial V) = ((k:ℝ):ℂ) • initial V := by
    rw [Complex.ofReal_natCast,regular_top hgr]
  have hb {x : EuclideanSpace ℂ V} {a : ℝ} (h : x ≠ 0) (ho : ⟪initial V,x⟫_ℂ = 0)
      (he : op (G.adjMatrix ℂ) x = (a:ℂ) • x) : a/k ≤ limitRatio k := by
    have hf : x.ofLp ≠ 0 := fun e => h (by ext1 i; exact congrFun e i)
    apply ratio_bound hg hx hk _ (Orbit.zero_sum hn ho) hf
    funext i
    rw [← at_vertex,he]
    rfl
  have hu (x) (ho : ⟪initial V,x⟫_ℂ = 0)
      (h : op (G.adjMatrix ℂ) x = ((k:ℝ):ℂ) • x) : x = 0 := by
    by_contra he
    have ha := hb he ho h
    rw [div_self (by positivity)] at ha
    exact (ratio_range hk).2.not_ge ha
  obtain ⟨e,i,E,hi,hv,he⟩ := preferred_basis (graph_hermitian G) (initial_norm hn) ht hu
  refine ⟨hgr,hk,e,i,E,hi,hv,he,?_⟩
  intro j hj
  have ho : ⟪initial V,e j⟫_ℂ = 0 := by rw [← hi]; exact e.orthonormal.2 hj.symm
  exact hb (e.orthonormal.ne_zero j) ho (hv j)

/-- Failure of an actual constant normalized gap is rare at every
fixed regular degree at least three. -/
theorem band_law (hk : 3 ≤ k) :
    Tendsto (fun n => (draw (Fin n) k).real {G | ¬ConnectedBand G k (limitRatio k)})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (expansion_law hk)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact draw_mono fun G hg hb hx => hb (band hg hx (by omega) (by simpa using hn))

/-- Actual probability one in the limit along admissible orders. -/
theorem probability_one {P : ∀ n, SimpleGraph (Fin n) → Prop}
    (ht : Tendsto (fun n => (draw (Fin n) k).real {G | ¬ P n G}) atTop (𝓝 0))
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (hl : ∀ᶠ m in atTop, Legal k (f m)) :
    Tendsto (fun m => (draw (Fin (f m)) k).real {G | P (f m) G}) atTop (𝓝 1) := by
  have he := (ht.comp hf).const_sub 1
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hl] with m hm
  let _ : IsProbabilityMeasure (draw (Fin (f m)) k) := normalized hm
  have hh : (draw (Fin (f m)) k).real {G | ¬P (f m) G} =
      1-(draw (Fin (f m)) k).real {G | P (f m) G} :=
    probReal_compl_eq_one_sub (μ := draw (Fin (f m)) k) (graph_measurable {G | P (f m) G})
  rw [Function.comp_apply,hh,sub_sub_cancel]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
