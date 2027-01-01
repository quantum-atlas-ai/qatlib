/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CubicScaling
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Convergence of the physical negative eigenvalue from scaled detuning

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- The normalized negative root on the positive-coupling branch. Values
outside this branch are set to zero only to form total sequences. -/
def groundPoint (n d : ℕ) [NeZero n] (γ : ℝ) :=
  if hg : 0 < γ then (groundCoordinate_exists n d hg).choose else 0

/-- The corresponding energy before rescaling. -/
def branchEnergy (n d : ℕ) [NeZero n] (γ : ℝ) :=
  scaledLevel n γ (groundPoint n d γ)

theorem groundPoint_spec (n d : ℕ) [NeZero n] {γ : ℝ} (hg : 0 < γ) :
    GroundCoordinate n d γ (groundPoint n d γ) := by
  rw [groundPoint,dite_eq_left hg]
  exact (groundCoordinate_exists n d hg).choose_spec.1

theorem branchEnergy_spec (n d : ℕ) [NeZero n] {γ : ℝ} (hg : 0 < γ) :
    branchEnergy n d γ < 0 ∧ secular γ n d (branchEnergy n d γ) = 1 ∧
    ∀ w : V n d, ∃ i, level γ w i = branchEnergy n d γ ∧ ∀ l, l ≠ i → 0 < level γ w l := by
  have h := groundPoint_spec n d hg
  exact ⟨scaledLevel_neg hg h.1,(groundCoordinate_iff hg h.1).mp h,h.spectrum hg⟩

/-- Pointwise convergence of the finite first moment after the prescribed
scaling suffices for the actual eigenvalue to have the limiting coordinate. -/
theorem groundPoint_limit (hd : d ≤ 3) {x a : ℝ} (hx : x < 0) (ha : limitResponse d x = a)
    {g : ℕ → ℝ} (hg : ∀ᶠ k in atTop, 0 < g k)
    (ht : Tendsto (fun k : ℕ => scaledDetuning (k+1) d (g k)) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => groundPoint (k+1) d (g k)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,N,hN⟩ := response_root_approx hd hx ha he
  filter_upwards [eventually_ge_atTop N,hg,Metric.tendsto_nhds.mp ht δ hδ] with k hk hkp hkt
  rw [Real.dist_eq] at hkt ⊢
  exact hN (k+1) (by omega) _ _ hkt.le (groundPoint_spec _ _ hkp)

theorem branchEnergy_rescaled (n d : ℕ) [NeZero n] (γ : ℝ) :
    (n:ℝ)^2 * branchEnergy n d γ = 4*π^2*γ * groundPoint n d γ := by
  have hn := NeZero.pos n
  rw [branchEnergy,scaledLevel]
  field_simp

/-- The negative level in (102) converges in the units of (102), with
the limiting root determined by the shifted detuning. -/
theorem cubic_ground_limit (a : ℝ) {x : ℝ} (hx : x < 0)
    (ha : limitResponse 3 x = a + cubicCorrection) :
    Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^2 * branchEnergy (k+1) 3 (cubicCoupling a (k+1)))
      atTop (𝓝 (4*π^2*continuum 3*x)) := by
  have hg := (cubicCoupling_limit a).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun k : ℕ => scaledDetuning (k+1) 3 (cubicCoupling a (k+1)))
      atTop (𝓝 (a + cubicCorrection)) := by
    simp_rw [cubic_detuning_eq]
    exact (cubicOffset_limit.comp (tendsto_add_atTop_nat 1)).const_add _
  have hu := groundPoint_limit (by decide) hx ha
    (hg.eventually (Ioi_mem_nhds continuum_three_pos)) ht
  simp_rw [branchEnergy_rescaled]
  exact (hg.const_mul _).mul hu

/-- The corrected root is strictly closer to zero than the root obtained
after dropping the finite-volume first-moment error. -/
theorem cubic_root_shift (a : ℝ) :
    ∃ x y : ℝ, x < y ∧ y < 0 ∧ limitResponse 3 x = a ∧
      limitResponse 3 y = a + cubicCorrection ∧
      Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^2 * branchEnergy (k+1) 3 (cubicCoupling a (k+1)))
        atTop (𝓝 (4*π^2*continuum 3*y)) := by
  obtain ⟨x,⟨hx,ha⟩,_⟩ := negative_response_root (d:=3) (by decide) le_rfl a
  obtain ⟨y,⟨hy,hb⟩,_⟩ :=
    negative_response_root (d:=3) (by decide) le_rfl (a+cubicCorrection)
  refine ⟨x,y,?_,hy,ha,hb,cubic_ground_limit a hy hb⟩
  apply ((limitResponse_strict (d:=3) le_rfl).lt_iff_lt hx hy).mp
  rw [ha,hb]
  linarith [cubicCorrection_pos]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
