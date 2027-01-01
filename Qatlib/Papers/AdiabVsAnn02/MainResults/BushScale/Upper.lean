/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.TrialLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cube-root upper bound on the original ordered gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Moving ground modes exist along every preterminal sequence with
unbounded total remaining transverse coefficient. -/
theorem moving_states (hU : (U : Filter ℕ) ≤ atTop) (hs : ∀ᶠ n in U, S n ∈ Set.Icc (0:ℝ) 1)
    (ht : Tendsto (fun n => N n*(1-S n)) U atTop) : ∃ X, Setup U S X := by
  have hv : ∀ᶠ n in U, ∃ x, Band n (S n) x := by
    filter_upwards [(eventually_ge_atTop 1).filter_mono hU,hs,
      ht.eventually (eventually_ge_atTop 2)] with n hn h₁ h₂
    have hh : S n < 1 := h₁.2.lt_of_ne (fun e => by rw [e,sub_self,mul_zero] at h₂;norm_num at h₂)
    obtain ⟨x,_,g⟩ := Regular.rival ⟨hn,⟨h₁.1,hh⟩,h₂⟩
    exact ⟨x,g.band⟩
  obtain ⟨X,hX⟩ := select hv
  exact ⟨X,hU,hX,ht⟩

/-- At the exact scalar critical parameter, two independent localized
states bound the true gap by one fixed multiple of the cube-root scale. -/
theorem critical_upper : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, bushGapAt n critical ≤ K*core n := by
  suffices ∃ m : ℕ, ∀ n ≥ m, bushGapAt n critical ≤ 2*m*core n by
    obtain ⟨m,hm⟩ := this
    refine ⟨2*m+1,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (hm n hn).trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (core_pos n).le)
  by_contra! h
  obtain ⟨U,K,hU,hK,hf⟩ := Critical.diagonal
    (Q := fun n m => 2*m*core n < bushGapAt n critical) h
  have ht : Tendsto (fun n => N n*(1-critical)) U atTop := by
    have he := (size_top hU).const_mul_atTop (sub_pos.mpr critical_single.time.2)
    exact he.congr' (Eventually.of_forall fun _ => mul_comm _ _)
  obtain ⟨X,g⟩ := moving_states (S := fun _ => critical) hU
    (Eventually.of_forall fun _ => ⟨critical_single.start,critical_single.time.2.le⟩) ht
  have hh := (critical_basin g).gap_upper ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
  obtain ⟨n,hn,he⟩ := (hf.and hh).exists
  exact hn.not_ge he

/-- The path minimum is no larger than this critical upper bound.
The critical test time need not minimize the finite spectrum. -/
theorem minimum_upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, bushGap n ≤ K*core n := by
  obtain ⟨K,hK,he⟩ := critical_upper
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with n hn
  rw [← minimum_eq]
  exact (minimum_le n 1 ⟨critical_single.start,critical_single.time.2.le⟩).trans
    ((gap_eq n _).trans_le hn)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
