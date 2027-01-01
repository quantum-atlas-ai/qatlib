/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence of the physical diagonal and of the finite ground energy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- The factor from the corrected field tends to one. -/
theorem factor_limit (hl : l ≤ atTop) : Tendsto factor l (𝓝 1) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub (mesh hl 1)
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).sub (mesh hl 2)
  simpa only [factor,sub_zero,one_mul] using! h₁.mul h₂

/-- Squeeze against the same vanishing error as in the finite coherent bound. -/
theorem squeeze_error {A B : ℕ → ℝ} (hl : l ≤ atTop) (h : Tendsto B l (𝓝 b))
    (he : ∀ᶠ n in l, A n ∈ Set.Icc (B n-error q n) (B n)) :
    Tendsto A l (𝓝 b) := by
  have h₀ := h.sub ((error_limit q).mono_left hl)
  rw [sub_zero] at h₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)

/-- Limit of the rescaled diagonal cost at moving weights. -/
theorem cost_limit (q : ℕ) (hl : l ≤ atTop) (hi : ∀ᶠ n in l, I n ≤ n)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => cost q n (I n)) l (𝓝 (gSym q u)) := by
  have hc : Continuous (gSym q) := by unfold gSym; fun_prop
  refine squeeze_error (q := q) hl ((hc.tendsto u).comp hu) ?_
  filter_upwards [hi,(eventually_ge_atTop 1).filter_mono hl] with n hin hn
  exact cost_bounds q hn hin

/-- Along a varying path, the rescaled true ground energy tends to the scalar minimum. -/
theorem ground_limit (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 s))
    (hm : ∀ᶠ n in l, Mode q n (S n) (X n)) :
    Tendsto (fun n => E q (clip n (X n)) (S n)) l (𝓝 (bottom q s)) := by
  refine squeeze_error (q := q) hl (((continuous_bottom q).tendsto s).comp hs) ?_
  filter_upwards [hm,(eventually_ge_atTop 1000000).filter_mono hl] with n h hn
  exact ground_range hn ⟨h.time.1,h.time.2.le⟩ h.ground

/-- Convergence of the finite diagonal excess including both lattice endpoints. -/
theorem excess_limit (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 s))
    (hm : ∀ᶠ n in l, Mode q n (S n) (X n)) (hi : ∀ᶠ n in l, I n ≤ n)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => excess q n (I n) (S n) (X n)) l (𝓝 (onsite q s u-bottom q s)) := by
  have hd := (((hs.const_sub 1).const_mul 2).mul (factor_limit hl)).add
    (hs.mul (cost_limit q hl hi hu))
  rw [mul_one] at hd
  refine (hd.sub (ground_limit hl hs hm)).congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
  exact (excess_eq q hn _ _ _).symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
