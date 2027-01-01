/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliFit
public import Mathlib.Topology.Order.LocalExtr

/-!
# Local minima of the linearized QITE fit

The statement after Eq. (5) of arXiv:1901.07653v3 is read in the
optimization sense of no suboptimal local minima. The squared
residual has actual minimizers. The conclusions here concern the
linearized fit with unrestricted real coefficients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FitMinimum

open Matrix Filter Topology RealFit FitDirection
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {I J : Type*} [Fintype I] [Fintype J]
variable {P : J → Matrix I I ℂ} {ψ Δ : State I} {a b : J → ℝ}

/-- Every step toward a normal-equation solution with fraction strictly
between zero and one improves a nonoptimal coefficient vector. -/
theorem descent (hb : system P ψ *ᵥ b = rhs P ψ Δ)
    (ha : system P ψ *ᵥ a ≠ rhs P ψ Δ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    loss P ψ Δ (a + t • (b - a)) < loss P ψ Δ a := by
  have hne : synthesis P ψ a - synthesis P ψ b ≠ 0 := by
    intro h
    apply ha
    rw [RealFit.normal_iff, sub_eq_zero.mp h]
    exact (RealFit.normal_iff _ _ _ _).mp hb
  have h :
      synthesis P ψ (a + t • (b - a)) - synthesis P ψ b =
        (1 - t) • (synthesis P ψ a - synthesis P ψ b) := by
    rw [map_add, map_smul, map_sub, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  rw [excess P ψ Δ hb, excess P ψ Δ hb a, h, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ht'), mul_pow]
  exact add_lt_add_right
    (mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr hne) 2) (by nlinarith)) _

/-- A local minimizer solves the same normal equation as a global one,
even with a linearly dependent generator family. -/
theorem local_iff :
    IsLocalMin (loss P ψ Δ) a ↔ system P ψ *ᵥ a = rhs P ψ Δ := by
  constructor
  · intro ha
    by_contra he
    obtain ⟨b,hb⟩ := solvable P ψ Δ
    have hc : Continuous (fun t : ℝ => a + t • (b-a)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun t : ℝ => a + t • (b-a)) (𝓝[>] 0) (𝓝 a) := by
      simpa using (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
    have hmin : ∀ᶠ t : ℝ in 𝓝[>] 0, loss P ψ Δ a ≤ loss P ψ Δ (a + t • (b-a)) :=
      ht.eventually ha
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,h,ht₀,ht₁⟩ := (hmin.and (hpos.and hlt)).exists
    exact (descent hb he ht₀ ht₁).not_ge h
  · intro ha
    exact Eventually.of_forall ((minimizer_iff _ _ _ _).mpr ha)

/-- All local minima are global minima. -/
theorem global_iff :
    IsLocalMin (loss P ψ Δ) a ↔ ∀ b, loss P ψ Δ a ≤ loss P ψ Δ b :=
  local_iff.trans (minimizer_iff _ _ _ _).symm

/-- There is always at least one local and global minimizer. -/
theorem exists_minimum (P : J → Matrix I I ℂ) (ψ Δ : State I) :
    ∃ a, IsLocalMin (loss P ψ Δ) a ∧ ∀ b, loss P ψ Δ a ≤ loss P ψ Δ b := by
  obtain ⟨a,ha⟩ := solvable P ψ Δ
  exact ⟨a,local_iff.mpr ha,(minimizer_iff _ _ _ _).mpr ha⟩

/-- In the plus-state example every printed Eq. (13) solution has
strictly improving perturbations arbitrarily close to it. -/
theorem printed_not_local {τ : ℝ} (hτ : 0 < τ) :
    let Δ := displacement PauliFit.input pauliZ τ
    ∀ a, system pauliMatrix PauliFit.input *ᵥ a = -rhs pauliMatrix PauliFit.input Δ →
      ¬ IsLocalMin (loss pauliMatrix PauliFit.input Δ) a := by
  intro Δ a ha hmin
  exact ((PauliFit.equation13_counterexample hτ).2 a ha).not_ge (global_iff.mp hmin (-a))

end Qatlib.Papers.QImagTime19.MainResults.FitMinimum
