/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unitary group obtained as a pointwise limit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]


variable {F : ℕ → Flow V}

/-- The common isometry bound passes pointwise Cauchy
convergence from a dense set of inputs to the entire space. -/
theorem cauchy_dense {ι : Type} {e : ι → V} (he : DenseRange e)
    (h : ∀ v t, CauchySeq fun n => (F n).act t (e v)) (t : ℝ) (v : V) :
    CauchySeq fun n => (F n).act t v := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨w,hw⟩ := he.exists_dist_lt v (show 0 < ε/3 by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h w t) (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have hh := hN m hm n hn
  refine (dist_triangle _ ((F m).act t (e w)) _).trans_lt ?_
  have ht := dist_triangle ((F m).act t (e w)) ((F n).act t (e w)) ((F n).act t v)
  rw [LinearIsometryEquiv.dist_map,dist_comm (e w)] at ht
  rw [LinearIsometryEquiv.dist_map]
  linarith

/-- If a sequence of isometries converges pointwise, the
limit also controls input sequences converging to the tested
point. -/
theorem varying {G : ℕ → Gate V} {x : ℕ → V} {v w : V}
    (hg : Tendsto (fun n => G n v) atTop (𝓝 w))
    (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => G n (x n)) atTop (𝓝 w) := by
  have hh : Tendsto (fun n => G n (x n) - G n v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub,LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hx
  simpa only [sub_add_cancel,zero_add] using hh.add hg

/-- The pointwise limit of a Cauchy family of unitary groups
is a unitary group. The inverse is given by the opposite time. -/
theorem group_limit [CompleteSpace V] (h : ∀ t : ℝ, ∀ v : V, CauchySeq fun n => (F n).act t v) :
    ∃ U : ℝ → Gate V,
      (∀ t v, Tendsto (fun n => (F n).act t v) atTop (𝓝 (U t v))) ∧
      (∀ v, U 0 v = v) ∧ ∀ s t v, U (s+t) v = U s (U t v) := by
  choose W hw using fun t v => cauchySeq_tendsto_of_complete (h t v)
  have hz (v : V) : W 0 v = v := by
    refine tendsto_nhds_unique (hw 0 v) ?_
    simp only [Flow.zero]
    exact tendsto_const_nhds
  have ha (s t : ℝ) (v : V) : W (s+t) v = W s (W t v) := by
    have he := varying (G := fun n => (F n).act s) (hw s _) (hw t v)
    exact tendsto_nhds_unique (hw (s+t) v) (by simpa only [Flow.add] using he)
  let U : ℝ → Gate V := fun t =>
    { toFun := W t
      invFun := W (-t)
      left_inv := fun v => by rw [← ha,neg_add_cancel,hz]
      right_inv := fun v => by rw [← ha,add_neg_cancel,hz]
      map_add' := fun v w => tendsto_nhds_unique (hw t (v+w))
        (by simpa only [map_add] using (hw t v).add (hw t w))
      map_smul' := fun c v => tendsto_nhds_unique (hw t (c • v))
        (by simpa only [map_smul,RingHom.id_apply] using (hw t v).const_smul c)
      norm_map' := fun v => tendsto_nhds_unique (hw t v).norm
        (by simp only [LinearIsometryEquiv.norm_map];exact tendsto_const_nhds) }
  exact ⟨U,hw,hz,ha⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
