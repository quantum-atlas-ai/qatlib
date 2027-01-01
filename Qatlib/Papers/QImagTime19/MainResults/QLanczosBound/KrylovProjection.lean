/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovStability
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Operator-norm limit of finite QLanczos subspaces

The small-step limit on p. 5 of arXiv:1901.07653v3 holds in the
metric given by the norm of the difference of orthogonal projections.
The Krylov degree is fixed. Redundant columns are allowed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovProjection

open Matrix
open scoped Matrix.Norms.L2Operator
open Pencil Trajectory EvenTable
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι} {m : ℕ}
open Filter Topology KrylovSpace KrylovLimit KrylovStability
open scoped InnerProductSpace

variable {l : Filter ℝ} [l.NeBot]

/-- Every limit of converging trial states, even along a refinement of the
punctured neighborhood, belongs to the classical Krylov space. -/
theorem no_extra_direction (hψ : ψ ≠ 0) (hl : l ≤ 𝓝[≠] (0:ℝ))
    {f : ℝ → State ι} {x : State ι} (hf : Tendsto f l (𝓝 x))
    (hm : ∀ᶠ τ in l, f τ ∈ trialSpace (columns H τ ψ m)) :
    x ∈ space H ψ m := by
  have hn : ∀ᶠ τ in l, τ ≠ 0 := hl self_mem_nhdsWithin
  have hv : ∀ᶠ τ in l, f τ ∈ space (difference H τ) ψ m := by
    filter_upwards [hm,hn] with τ h hτ
    rwa [← qlanczos_eq H hτ hψ]
  by_cases hi : LinearIndependent ℂ (powers H ψ m)
  · by_contra hx
    let g : ℝ → Fin (m+2) → State ι := fun τ => Fin.cons (f τ) (powers (difference H τ) ψ m)
    have ht : Tendsto g l (𝓝 (Fin.cons (α := fun _ : Fin (m+2) => State ι) x (powers H ψ m))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      cases i using Fin.cases with
      | zero => exact hf
      | succ i =>
        simp only [g, Fin.cons_succ]
        exact (power_tendsto H ψ i.val).mono_left hl
    have ho : LinearIndependent ℂ (Fin.cons (α := fun _ : Fin (m+2) => State ι) x (powers H ψ m)) := hi.finCons hx
    obtain ⟨τ,hi',hv'⟩ := ((ht.eventually ho.eventually).and hv).exists
    exact (linearIndependent_finCons.mp hi').2 hv'
  · refine (space H ψ m).closed_of_finiteDimensional.mem_of_tendsto hf ?_
    filter_upwards [hv,hn] with τ hv' hτ
    rw [change_generator H ψ hτ] at hv'
    exact filter_space_le (stable_of_dependent hψ hi) τ m hv'

/-- The projection onto the exact normalized QLanczos columns. -/
def projector (H : Matrix ι ι ℂ) (ψ : State ι) (m : ℕ) (τ : ℝ) :
    State ι →L[ℂ] State ι := (trialSpace (columns H τ ψ m)).starProjection

private theorem unique_limit (hψ : ψ ≠ 0) (hl : l ≤ 𝓝[≠] (0:ℝ))
    {A : State ι →L[ℂ] State ι} (ha : Tendsto (projector H ψ m) l (𝓝 A)) :
    A = (space H ψ m).starProjection := by
  ext x : 1
  have hc : Continuous (fun B : State ι →L[ℂ] State ι => B x) := continuous_id.clm_apply continuous_const
  have he : Tendsto (fun τ => projector H ψ m τ x) l (𝓝 (A x)) := (hc.tendsto A).comp ha
  have hm : A x ∈ space H ψ m := no_extra_direction hψ hl he
    (Eventually.of_forall fun τ => ((trialSpace (columns H τ ψ m)).orthogonalProjectionOnto x).property)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm
  intro y hy
  obtain ⟨f,hf,hfy⟩ := approximate hψ hy
  have ht : Tendsto (fun τ => ⟪x - projector H ψ m τ x,f τ⟫_ℂ) l (𝓝 ⟪x - A x,y⟫_ℂ) :=
    (tendsto_const_nhds.sub he).inner (hf.mono_left hl)
  have hz : Tendsto (fun _ : ℝ => (0:ℂ)) l (𝓝 ⟪x - A x,y⟫_ℂ) := by
    apply ht.congr'
    have hn : ∀ᶠ τ in l, τ ≠ 0 := hl self_mem_nhdsWithin
    filter_upwards [hn] with τ hτ
    exact (trialSpace (columns H τ ψ m)).starProjection_inner_eq_zero x _ (hfy τ hτ)
  exact tendsto_nhds_unique hz tendsto_const_nhds

/-- For any fixed degree, the physical QLanczos projector converges in
operator norm to the classical Krylov projector. There is no independence,
gap or conditioning hypothesis on the sampled columns. -/
theorem projector_tendsto (H : Matrix ι ι ℂ) (hψ : ψ ≠ 0) (m : ℕ) :
    Tendsto (projector H ψ m) (𝓝[≠] (0:ℝ)) (𝓝 (space H ψ m).starProjection) := by
  let : ProperSpace (State ι →L[ℂ] State ι) := FiniteDimensional.proper_rclike ℂ _
  apply (isCompact_closedBall (0 : State ι →L[ℂ] State ι) 1).tendsto_nhds_of_unique_mapClusterPt
  · refine Eventually.of_forall fun τ => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (trialSpace (columns H τ ψ m)).starProjection_norm_le
  intro A _ hA
  let L := Filter.comap (projector H ψ m) (𝓝 A) ⊓ 𝓝[≠] (0:ℝ)
  have : L.NeBot := Filter.neBot_inf_comap_iff_map'.mpr hA
  exact unique_limit (l := L) hψ inf_le_right (tendsto_iff_comap.mpr inf_le_left)

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovProjection
