/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicSuperpose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fractional offset of the median edge and its effect on the two exponentials

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e τ ρ ξ η : ℝ}

/-- Keep the full subcell error when evaluating an exponential at the cut. -/
structure LatticeAt (U : Ultrafilter ℕ) (c τ : ℝ) (I : ℕ → ℕ) : Prop where
  point : Tendsto (fun n => position n (I n)) U (𝓝 c)
  offset : Tendsto (fun n : ℕ => (n:ℝ)*(position n (I n)-c)) U (𝓝 τ)

/-- On every ultrafilter the lower rounding has an offset between −1 and 0. -/
theorem rounding (hU : (U : Filter ℕ) ≤ atTop) (hc : 0 < c) :
    ∃ τ ∈ Set.Icc (-1:ℝ) 0, LatticeAt U c τ (grid c) := by
  have hs : ∀ᶠ n : ℕ in U, (n:ℝ)*(position n (grid c n)-c) ∈ Set.Icc (-1:ℝ) 0 := by
    filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with n hn
    obtain ⟨ha,hb⟩ := Prefactor.grid_error hn hc.le
    have ht : -step n ≤ position n (grid c n)-c := by
      unfold step
      linarith only [ha]
    have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    rw [mul_neg,size_step hn] at hu
    exact ⟨hu,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hb)⟩
  obtain ⟨τ,hτ,he⟩ := compact_limit
    (S := fun n : ℕ => (n:ℝ)*(position n (grid c n)-c)) hs
  exact ⟨τ,hτ,grid_limit hU hc.le,he⟩

/-- The neighboring offset is exactly one greater. -/
theorem LatticeAt.next (h : LatticeAt U c τ I) (hU : (U : Filter ℕ) ≤ atTop) :
    LatticeAt U c (τ+1) (fun n => I n+1) := by
  refine ⟨right_limit hU h.point,(h.offset.add_const 1).congr' ?_⟩
  filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with n hn
  rw [position_step]
  have ht := size_step hn
  unfold step at ht
  linear_combination -ht

/-- A first derivative suffices even if the grid hits the median exactly
infinitely often, since the secant is extended by the derivative. -/
theorem LatticeAt.linear (h : LatticeAt U c τ I) (hf : HasDerivAt F p c) :
    Tendsto (fun n : ℕ => (n:ℝ)*(F (position n (I n))-F c)) U (𝓝 (τ*p)) := by
  have hd := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp h.point
  rw [dslope_same,hf.deriv] at hd
  apply (h.offset.mul hd).congr'
  filter_upwards with n
  have he := sub_smul_dslope F c (position n (I n))
  rw [smul_eq_mul] at he
  rw [Function.comp_apply,mul_assoc,he]

/-- Central profile after removing the common exponentially small factor. -/
theorem Reach.central (h : Reach q t a b σ d G₀)
    (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto S U (𝓝 κ))
    (hi : LatticeAt U c τ I) (hx : c ∈ lane a b)
    (hd : σ*(c-d) < 0) (he : path q t a b c = G₀) (D : ℝ) :
    Tendsto (fun n : ℕ => exp (n*G₀)*capped q n t a b σ d (S n) D (I n)) U
      (𝓝 (exp (gain q t a b κ c-τ*pitch q t a b c))) := by
  have hp := hi.linear (h.path_derivative hx)
  have hg := (h.gain_cont hx κ).tendsto.comp (hi.point.prodMk_nhds hk)
  have hz := ((width_limit.mono_left hU).const_mul (σ*D)).mul (hi.point.sub_const a)
  have ht := ((hg.sub hp).add hz).rexp
  rw [mul_zero,zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards [((hi.point.sub_const d).const_mul σ).eventually (gt_mem_nhds hd)] with n hn
  rw [capped,ite_eq_left hn.le,sample,wave,← exp_add,Function.comp_apply,he]
  congr 1
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
