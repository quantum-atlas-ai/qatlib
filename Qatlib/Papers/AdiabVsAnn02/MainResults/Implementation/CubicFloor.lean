/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicControl
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Coercive
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.PeakLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground-energy and row-sum bounds uniformly in the crossing window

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

/-- Row sum with the sign of the hopping term retained. -/
def floorAt (q n : ℕ) (s : ℝ) (i : ℕ) := height q n s i-nextBond n i s-prevBond n i s

/-- The detuning is expressed exactly in units of one mesh. -/
theorem time_distance (hk : |κ| ≤ M) (n : ℕ) (t : ℝ) : dist (whenAt n t κ) t ≤ M/n := by
  rw [Real.dist_eq,whenAt,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (show 0 ≤ step n by unfold step; positivity)]
  exact (mul_le_mul_of_nonneg_left hk
    (show 0 ≤ step n by unfold step; positivity)).trans_eq (by unfold step; ring)

/-- A convergent rescaled shift always gives the scalar crossing as its time limit. -/
theorem when_limit (hl : l ≤ atTop) (hk : Tendsto S l (𝓝 κ)) (t : ℝ) :
    Tendsto (fun n => whenAt n t (S n)) l (𝓝 t) := by
  simpa [whenAt] using (((step_limit.mono_left hl).mul hk).const_add t)

/-- A coherent trial places both states within one mesh times a constant
of the scalar ground energy. -/
theorem LowState.ceiling (hw : Wells q t θ φ) (hn : 1000000 ≤ n) (hk : |κ| ≤ M)
    (hf : LowState q n (whenAt n t κ) E f) :
    E ≤ bottom q t+(M*bound q+1)*step n := by
  obtain ⟨g,hg,h⟩ := hf.near
  have hb := hw.2.2.2.1.scaled
  have he := coherent_bound hn ⟨hg.time.1,hg.time.2.le⟩ hg.ground hb.1
  have hd := (abs_le.mp (potential_change q (time_distance hk n t) hb.1)).2
  have hh : 0 < n := by omega
  have hs : step n^2 ≤ step n := by
    rw [sq]
    exact mul_le_of_le_one_right (step_pos hh).le (step_le_one hh)
  rw [hb.value]
  unfold Prefactor.level at h
  apply h.trans
  rw [add_mul,one_mul,show M*bound q*step n = M*bound q/n by unfold step; ring]
  linarith only [he,hd,hs]

/-- A row-sum limit applicable even to the two extreme weights. -/
theorem floor_limit (q : ℕ) (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 t))
    (hi : ∀ᶠ n in l, I n ≤ n)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 x)) :
    Tendsto (fun n => floorAt q n (S n) (I n)) l (𝓝 (V q t x)) := by
  have hd := (((hs.const_sub 1).const_mul 2).mul (factor_limit hl)).add
    (hs.mul (cost_limit q hl hi hu))
  rw [mul_one] at hd
  have hh : Tendsto (fun n => height q n (S n) (I n)) l (𝓝 (ActionRate.onsite q t x)) := by
    apply hd.congr'
    filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
    have he := excess_eq q hn (I n) (S n) (fun _ => 0)
    rw [excess,sub_left_inj] at he
    exact he.symm
  have he := (hh.sub (next_limit hl hs hu)).sub (prev_limit hl hs hu)
  rw [sub_sub,← two_mul,dispersion] at he
  exact he

/-- The constant reference function gives the kinetic lower bound. -/
theorem State.floor_bound (hf : State q n s E f) (hs : s ≤ 1) :
    ∑ i ∈ range (n+1), floorAt q n s i*f i^2 ≤ E := by
  have he : form q n s f = E := by
    calc
      _ = E*(∑ i ∈ range (n+1), f i^2) := by
        rw [form,mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [hf.row i (Nat.le_of_lt_succ (mem_range.mp hi))]
        ring
      _ = E := by rw [hf.unit,mul_one]
  rw [← he,represent q s _ (w := fun _ => 1) (fun _ => zero_lt_one)]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => jump_nonneg hs (fun _ => zero_lt_one) _ _)
  simp only [localValue,applyRow,mul_one,div_one,floorAt,le_refl]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
