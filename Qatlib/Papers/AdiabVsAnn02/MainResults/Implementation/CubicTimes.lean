/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicBalanced
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical small-gap times from the two independent selection rules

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

/-- A finite parameter in the inverse-size window with a small unscaled gap. -/
structure Candidate (q n : ℕ) (t M κ : ℝ) (f : ℕ → ℝ) : Prop where
  shift : |κ| ≤ M
  mode : Mode q n (whenAt n t κ) f
  small : symGapAt q n (whenAt n t κ) ≤ 1

/-- Reparametrize an actual finite time, retaining the entire eigenvector. -/
theorem candidate_of (hn : 0 < n) (hd : dist s t ≤ M/n)
    (hm : Mode q n s f) (hg : symGapAt q n s ≤ 1) :
    ∃ κ, Candidate q n t M κ f ∧ whenAt n t κ = s := by
  have he : whenAt n t ((n:ℝ)*(s-t)) = s := by
    unfold whenAt
    rw [← mul_assoc,mul_comm (step n),size_step hn,one_mul,add_sub_cancel]
  refine ⟨_,⟨?_,by rw [he]; exact hm,by rw [he]; exact hg⟩,he⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
  rw [Real.dist_eq,le_div_iff₀ (by positivity)] at hd
  exact hd

/-- Every physical symmetric minimizer meets these conditions. -/
theorem minimizing_times (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, symGapAt q n s = symGap q n →
      ∃ κ f, Candidate q n t (Prefactor.width q (weight θ) (weight φ)) κ f ∧
        whenAt n t κ = s := by
  have hh := mesh le_rfl (Prefactor.width q (weight θ) (weight φ))
  filter_upwards [Prefactor.minimizers hw hq,upper_gap hw hq hw.action_pos,
    hh.eventually (gt_mem_nhds (sub_pos.mpr hw.1.2)),eventually_ge_atTop 4] with n h he hn hu
  intro s hs hg
  have hd := h s hs hg
  have ht : s < 1 := by
    have ha := (abs_le.mp (Real.dist_eq s t ▸ hd)).2
    linarith only [ha,hn]
  obtain ⟨f,hf⟩ := mode_exists hu hq ⟨hs.1,ht⟩
  rw [mul_zero,neg_zero,exp_zero] at he
  obtain ⟨κ,hk,hs'⟩ := candidate_of (by omega : 0 < n) hd hf (hg.trans_le he)
  exact ⟨κ,f,hk,hs'⟩

/-- Retain the original exact balance equation as well as both peaks. -/
theorem balanced_pair (hq : 3 ≤ q) :
    ∀ᶠ n in atTop, ∃ s f i j, Pair q n s f i j ∧ overlap (cut n) f f = 1/2 := by
  filter_upwards [eventually_ge_atTop 10000,small_cut] with n hn hs
  obtain ⟨s,f,h,hb⟩ := balanced_mode hq hn
  obtain ⟨ha,ha',ht⟩ := cut_inside hn
  have hk : cut n < n := by omega
  obtain ⟨i,hi,hi',h₁⟩ := left_max f hk
  obtain ⟨j,hj,hj',hj'',h₂⟩ := right_max f hk
  have hl := h.left_large hb hk.le h₁
  have hr := h.right_large hb h₂
  refine ⟨s,f,i,j,⟨h,hi'.resolve_left ?_,hj''.resolve_left ?_,hi,hj',hl,hr⟩,balanced_mass h hb⟩
  · rintro rfl
    exact hs _ _ _ h _ hk.le ha hl
  rintro rfl
  exact hs _ _ _ h _ hk ha' hr

/-- Independently selected balancing times also lie in the small-gap window. -/
theorem balanced_times (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∀ᶠ n in atTop, ∃ κ f, Candidate q n t (Prefactor.width q (weight θ) (weight φ)) κ f ∧
      overlap (cut n) f f = 1/2 := by
  apply all_limits
  intro U hU
  obtain ⟨S,hs⟩ := ActionRate.select ((balanced_pair hq).filter_mono hU)
  obtain ⟨X,hx⟩ := ActionRate.select hs
  obtain ⟨I,hi⟩ := ActionRate.select hx
  obtain ⟨J,hp⟩ := ActionRate.select hi
  have hh := hp.mono fun _ hn => hn.1
  obtain ⟨r,hr,hr'⟩ := exists_between (half_pos hw.action_pos)
  have ht := absorb hU tendsto_const_nhds (by linarith only [hr] : -2*r < 0) 128 5
  filter_upwards [hp,Prefactor.pair_frame hw hq hU hh,upper_pair hw hq hU hh hr hr',ht]
    with n he hf hu hg
  rw [mul_zero,exp_zero] at hg
  obtain ⟨κ,hk,_⟩ := candidate_of (by have := hf.1; omega : 0 < n)
    hf.2.2.1 he.1.1 (hu.trans hg)
  exact ⟨κ,X n,hk,he.2⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
