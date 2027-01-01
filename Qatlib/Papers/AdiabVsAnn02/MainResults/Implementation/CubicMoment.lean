/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform second moment about the nearer of the two wells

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

/-- Mean squared distance to the nearer well in physical coordinates. -/
def moment (a b : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), nearest a b (position n i)^2*f i^2

/-- The two orientations give the same moment. -/
theorem moment_swap (a b : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    moment a b n f = moment b a n f := by
  unfold moment nearest
  exact sum_congr rfl fun _ _ => by rw [min_comm]

/-- Concentration at the square-root scale for either low state. -/
theorem moment_bound (hw : Wells q t θ φ) (hq : 3 ≤ q) (hM : 0 < M) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      ∀ E : ℝ, ∀ f : ℕ → ℝ, LowState q n (whenAt n t κ) E f →
        moment (weight θ) (weight φ) n f ≤ R*step n := by
  obtain ⟨d,C,hd,hc,h⟩ := confining hw hq hM
  refine ⟨(M*bound q+1+C)/d,by unfold bound; positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1000000] with n he hn
  intro κ hk E f hf
  obtain ⟨g,hg,_⟩ := hf.near
  have ht := (hf.toState.floor_bound hf.time.2.le).trans (hf.ceiling hw hn hk)
  have hl := sum_le_sum (s := range (n+1)) fun i hi =>
    mul_le_mul_of_nonneg_right (he κ hk g hg i (Nat.le_of_lt_succ (mem_range.mp hi))) (sq_nonneg (f i))
  have hb := hl.trans ht
  simp only [sub_mul,add_mul,mul_assoc d,sum_sub_distrib,sum_add_distrib,← mul_sum,hf.unit,
    mul_one] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,moment]
  linarith only [hb]

/-- Transferring the moment bound to either side of a cut that stays
at distance at least δ from the other well. -/
theorem side_moment (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < δ) (hl : δ ≤ 1)
    (hn : 0 < n) (h : moment a b n f ≤ R*step n)
    {P : Finset ℕ} (hp : ∀ i ∈ P, i ≤ n ∧ δ ≤ |position n i-b|) :
    ∑ i ∈ P, zoom n a i^2*f i^2 ≤ R/δ^2 := by
  have hs : P ⊆ range (n+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hp i hi).1)
  have hm : ∀ i ∈ P, δ*|position n i-a| ≤ nearest a b (position n i) := by
    intro i hi
    have hu := Tracking.position_bounds hn (hp _ hi).1
    have he : |position n i-a| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [hu.1,hu.2,ha.1,ha.2]
    exact le_min (mul_le_of_le_one_left (abs_nonneg _) hl)
      ((mul_le_of_le_one_right hd.le he).trans (hp _ hi).2)
  rw [le_div_iff₀ (pow_pos hd 2),mul_comm]
  apply le_of_mul_le_mul_right _ (step_pos hn)
  refine le_trans ?_ h
  unfold moment
  rw [mul_sum,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply sum_le_sum
  intro i hi
  have h₁ := pow_le_pow_left₀ (mul_nonneg hd.le (abs_nonneg _)) (hm i hi) 2
  rw [zoom_abs hn,mul_pow,mul_pow,width_sq,sq_abs] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f i)))
  exact le_of_eq (by ring)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
