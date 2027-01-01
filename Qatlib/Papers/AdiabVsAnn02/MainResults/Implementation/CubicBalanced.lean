/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicScale
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Upper
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Balance at the auxiliary cut and projection at the median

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

/-- The original balancing cut has limiting fraction 37/80, strictly
between the two physical wells. -/
theorem cut_inside_limit (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop) :
    CutAt U (weight θ) (weight φ) cut := by
  obtain ⟨hl,hr⟩ := straddle hq hw.1 hw.2.2.2.1.scaled hw.2.2.2.2.scaled (locations hw).2.2
  have hs : weight θ < 37/80 := lt_of_not_ge fun he =>
    (right_of_cut hq hw.1.1 hw.2.2.2.1.scaled he).not_ge hl.le
  refine ⟨37/80,⟨hs,by linarith only [hr]⟩,?_⟩
  have hh := (step_limit.mono_left hU).const_sub (37/80:ℝ)
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  all_goals
    filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with n hn
    obtain ⟨h₁,h₂⟩ := support_split hn (le_refl (cut n)) (Nat.lt_succ_self (cut n))
    rw [position_step] at h₂
    change 37/80 ≤ position n (cut n)+step n at h₂
    linarith only [h₁,h₂]

/-- The finite balance condition is exactly one half of the probability. -/
theorem balanced_mass (h : Mode q n s f) (hb : imbalance (clip n f) = 0) :
    overlap (cut n) f f = 1/2 := by
  let F := fun i : ℕ => if i ≤ cut n then 2*(f i)^2 else 0
  have ht : (∑ i ∈ range (n+1), F i) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range F (n+1),← (Tracking.split_norm h.ground.1 hb).1]
    apply sum_congr rfl
    intro i _
    simp only [F,Tracking.left,clip]
    split
    · rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  have hm : cut n ≤ n := by unfold cut; omega
  have he : (∑ i ∈ range (cut n+1), F i) = 1 :=
    (sum_subset (range_mono (Nat.succ_le_succ hm)) (f := F) (by
      intro i _ hi
      rw [mem_range,not_lt] at hi
      exact ite_eq_right (by omega : ¬ i ≤ cut n))).trans ht
  have hh : (∑ i ∈ range (cut n+1), F i) = 2*overlap (cut n) f f := by
    rw [overlap,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show F i = _ from ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),sq]
  linarith only [he,hh]

/-- If the ground probability is balanced at the finite cut, the
off-diagonal projection saturates one half at any interior cut in the limit. -/
theorem Doublet.balanced_limit (h : Doublet U q t κ S A B X Y) (hw : Wells q t θ φ)
    (hq : 3 ≤ q) (hi : CutAt U (weight θ) (weight φ) I)
    (hb : ∀ᶠ n in U, overlap (cut n) (X n) (X n) = 1/2) :
    Tendsto (fun n => |overlap (I n) (X n) (Y n)|) U (𝓝 (1/2)) := by
  obtain ⟨α,β,μ,ν,hp⟩ := h.profiles hw hq
  have he := left_projection hw hq h.first h.first hp.xl hp.xl (cut_inside_limit hw hq h.first.large)
  have hl := tendsto_nhds_unique he (tendsto_const_nhds.congr' (hb.mono fun _ hn => hn.symm))
  have hh := (left_projection hw hq h.first h.second hp.xl hp.yl hi).abs
  rwa [(h.orthogonal hw hq hp).mixed hl] at hh

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
