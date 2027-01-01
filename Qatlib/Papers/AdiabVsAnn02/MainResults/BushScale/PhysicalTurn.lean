/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.TurnError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Approximation of the actual Schrödinger trajectory in the endpoint regime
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

open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T c : ℝ}

/-- Combining the spectral leakage with terminal concentration gives
a uniform estimate at elapsed time sT for the actual full-bit state. -/
theorem turn_bound (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (hT : 0 < T) (hε : ε < 1) (hc : Data.cost (path n).g ‖(path n).B‖ ≤ ε*T)
    (he : turnError n s r < 1) : ∃ a : ℂ, ‖a‖ = 1 ∧
      ‖elapsed n 1 T (s*T)-a • finalState n r‖ ≤ 2*ε+2*turnError n s r := by
  have h₀ : s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith only [hs.1],hs.2⟩
  have hh := (path n).duration h₀ hT hc (begins n) (ket_unit (uniform_unit n))
  rw [show (path n).H = generator n 1 from funext (path_eq n)] at hh
  change ‖(path n).P s (run n 1 T s)-run n 1 T s‖ ≤ ε at hh
  obtain ⟨v,hv,c,hdc⟩ := projected_line h₀ (run n 1 T s)
  rw [hdc,norm_sub_rev] at hh
  obtain ⟨a,ha,hu⟩ := phase (run_unit _ _ _ _) (ket_unit hv.1) hε hh
  obtain ⟨b,hb,hg⟩ := ground_phase hs hd hv he
  refine ⟨a*b,by rw [norm_mul,ha,hb,one_mul],?_⟩
  rw [elapsed,mul_div_cancel_right₀ _ hT.ne',evolution_full,finalState,
    ← map_smul,← map_sub,expand_norm,mul_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a • ket v) _).trans (add_le_add hu ?_)
  rw [← smul_sub,norm_smul,ha,one_mul]
  exact hg

/-- The width and ratio errors both vanish at the specified orientation. -/
theorem turn_error_zero (hd : Tendsto (fun n => residual n (S n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => turnRatio (S n) (driverScale n (S n))) atTop (𝓝 r)) :
    Tendsto (fun n => turnError n (S n) r) atTop (𝓝 0) := by
  have he := ((hd.const_mul 16).add (((hr.sub_const r).pow 2).const_mul 2)).sqrt
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,add_zero,sqrt_zero] at he
  exact he

/-- The state at a moving interpolation time converges, up to phase, to
the full-bit state supported on the two all-true ordinary assignments. -/
theorem turn_limit {A : ℕ → ℝ} (hA : Tendsto (fun n => A n/N n^3) atTop atTop)
    (hs : ∀ᶠ n in atTop, S n ∈ Set.Icc (1/2:ℝ) 1)
    (hd : Tendsto (fun n => residual n (S n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => turnRatio (S n) (driverScale n (S n))) atTop (𝓝 r)) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = 1) ∧ Tendsto (fun n =>
      ‖elapsed n 1 (A n) (S n*A n)-a n • finalState n r‖) atTop (𝓝 0) := by
  obtain ⟨E,hE,he⟩ := vanishing_error hA
  have hv := turn_error_zero hd hr
  let _ : Nonempty {a : ℂ // ‖a‖ = 1} := ⟨1,norm_one⟩
  have hh : ∀ᶠ n in atTop, ∃ a : {a : ℂ // ‖a‖ = 1},
      ‖elapsed n 1 (A n) (S n*A n)-a.val • finalState n r‖ ≤ 2*E n+2*turnError n (S n) r := by
    filter_upwards [he,hs,hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
      hE.eventually (gt_mem_nhds zero_lt_one),hv.eventually (gt_mem_nhds zero_lt_one)]
      with n ⟨ht,hc⟩ hn hl h₁ h₂
    obtain ⟨a,ha,h⟩ := turn_bound hn hl.le ht h₁ hc h₂
    exact ⟨⟨a,ha⟩,h⟩
  obtain ⟨a,ha⟩ := ActionRate.select hh
  have ht := (hE.const_mul 2).add (hv.const_mul 2)
  rw [mul_zero,add_zero] at ht
  exact ⟨fun n => (a n).val,fun n => (a n).property,
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ha ht⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
