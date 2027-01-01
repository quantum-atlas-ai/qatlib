/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Continuous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting limiting minimizers without assuming a unique optimal time
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Candidate leading coefficient of the path minimum in Eq. (47).
This definition uses only the scalar trial family. -/
def leading := sInf (Set.range splitting)

/-- The actual optimizing times at finite size. -/
def optimal (n : ℕ) (s : ℝ) : Prop :=
  s ∈ Set.Icc (0:ℝ) 1 ∧ bushGapAt n s = bushGap n

/-- The limiting splitting grows at least as the square root of the
absolute detuning, and has a strictly positive infimum. -/
theorem grows : ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 1+√|α| ≤ K*splitting α := by
  obtain ⟨K,hK,hh⟩ := BushScale.uniform_lower
  refine ⟨K,hK,fun α => ge_of_tendsto ((fixed_offset α).const_mul K) ?_⟩
  filter_upwards [hh,admissible α] with n h hs
  have hv := h _ hs
  rw [BushScale.gauge,windowAt,add_sub_cancel_left,abs_mul,abs_of_pos (mesh_pos _),
    mesh,sqrt_mul (sq_nonneg _),sqrt_sq (core_pos n).le] at hv
  change _ ≤ K*(bushGapAt n (critical+core n^2*α)/core n)
  rw [← mul_div_assoc,le_div_iff₀ (core_pos n)]
  linarith only [hv]

/-- Uniform positive lower bound for the scalar variational infimum. -/
theorem leading_pos : 0 < leading := by
  obtain ⟨K,hK,h⟩ := grows
  refine (one_div_pos.mpr hK).trans_le (le_csInf (Set.range_nonempty splitting) ?_)
  rintro _ ⟨x,rfl⟩
  exact (div_le_iff₀' hK).mpr ((le_add_of_nonneg_right (sqrt_nonneg _)).trans (h x))

/-- Every bounded limiting choice of optimal times realizes the same
minimum of the independent scalar problem. -/
theorem limiting_minimum (hU : (U : Filter ℕ) ≤ atTop)
    (hs : ∀ᶠ n in U, optimal n (S n))
    (ha : Tendsto (fun n => offset n (S n)) U (𝓝 α)) :
    (∀ y : ℝ, splitting α ≤ splitting y) ∧
      Tendsto (fun n => bushGap n/core n) U (𝓝 (splitting α)) := by
  have ht : Tendsto (fun n => bushGap n/core n) U (𝓝 (splitting α)) :=
    (split_limit hU ha).congr' (hs.mono fun _ h => by rw [h.2])
  refine ⟨fun y => le_of_tendsto_of_tendsto ht ((fixed_offset y).mono_left hU) ?_,ht⟩
  filter_upwards [(admissible y).filter_mono hU] with n hn
  rw [scaled,← gap_eq,← minimum_eq]
  exact div_le_div_of_nonneg_right (BushGap.minimum_le _ _ hn) (core_pos _).le

/-- Every choice of finite minimizers has bounded rescaled displacement.
Its ultrafilter limit attains the scalar infimum. -/
theorem minimizer_limit (hU : (U : Filter ℕ) ≤ atTop)
    (hs : ∀ᶠ n in U, optimal n (S n)) :
    ∃ α, splitting α = leading ∧ (∀ y, splitting α ≤ splitting y) ∧
      Tendsto (fun n => offset n (S n)) U (𝓝 α) ∧
      Tendsto (fun n => bushGap n/core n) U (𝓝 leading) := by
  obtain ⟨K,_,hh⟩ := BushScale.minimizers
  have he : ∀ᶠ n in U, offset n (S n) ∈ Set.Icc (-K) K := by
    filter_upwards [hs,hh.filter_mono hU] with n hn hv
    apply abs_le.mp
    rw [offset,abs_div,abs_of_pos (mesh_pos _),div_le_iff₀ (mesh_pos _)]
    exact hv _ hn.1 hn.2
  obtain ⟨α,_,ha⟩ := compact_limit he
  obtain ⟨hm,ht⟩ := limiting_minimum hU hs ha
  have hl : IsLeast (Set.range splitting) (splitting α) := by
    refine ⟨⟨α,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact hm y
  have hv : splitting α = leading := hl.csInf_eq.symm
  exact ⟨α,hv,hm,ha,by rwa [hv] at ht⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
