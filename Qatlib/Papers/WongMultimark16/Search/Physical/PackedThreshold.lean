/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedDetuning
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp single-pulse scale for the packed layout

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Finite-size terms in the upper bound at the tabulated time. -/
def fullLoss (m : ℕ) (γ : ℝ) := 8*(ρ m)^2 + 2*ρ m + 3*Real.pi*(ρ m+|γ-1|)

/-- The common phase cancels in the physical probability bound. -/
theorem full_ceiling (hm : 0 < m) (hv : v.1 ≠ i) (γ : ℝ) :
    chance (packed i v)
      (walk (generator (packed i v) γ) (Real.pi/2 * Real.sqrt m) (start m)) ≤
      share (fullRatio m γ) + fullLoss m γ := by
  have hh := generator_hermitian (packed i v) γ
  have ht : 0 ≤ Real.pi/2 * Real.sqrt m := by positivity
  have he := (full_detuned hm hv γ).endpoints hh ht (contract (packed i v))
    (club_norm hm i) (flat_error hm) (full_target hm i).le (full_input hm hv)
  refine (chance_norm _ ((walk_norm hh _ _).trans (start_norm hm))).trans (he.trans_eq ?_)
  unfold fullRemainder fullLoss
  linear_combination 3*Real.pi*(ρ m+|γ-1|) * sqrt_rho hm

/-- Diminishing errors in the upper bound require only the ordinary rate limit. -/
theorem full_loss_limit {g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun m => fullLoss m (g m)) atTop (𝓝 0) := by
  have ha := ((rho_limit.pow 2).const_mul 8).add (rho_limit.const_mul 2)
  have hb := (rho_limit.add (h.sub_const 1).abs).const_mul (3*Real.pi)
  simpa only [fullLoss,show (0:ℝ)^2 = 0 by norm_num,sub_self,abs_zero,mul_zero,zero_add]
    using ha.add hb

/-- Near the packed resonance γ→1, the exact requirement for success
at the prescribed time is o(1/√M) detuning from one. -/
theorem packed_iff {g : ℕ → ℝ} {f : (m : ℕ) → Finset (Vertex m)}
    (hf : ∀ᶠ m in atTop, ∃ (i : Label m) (v : Vertex m), v.1 ≠ i ∧ f m = packed i v)
    (hg : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun m => chance (f m) (walk (generator (f m) (g m))
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) ↔ FullTuned g := by
  refine ⟨fun hs => ?_,packed_success hf⟩
  have hd : Tendsto (fun m => fullRatio m (g m)) atTop (𝓝 0) := by
    apply detuning_necessary hs (full_loss_limit hg)
    filter_upwards [hf,eventually_gt_atTop 0] with m h hm
    obtain ⟨i,v,hv,hf⟩ := h
    rw [hf]
    exact full_ceiling hm hv _
  have he := hd.mul_const 2
  rw [zero_mul] at he
  exact he.congr fun m => div_mul_cancel₀ _ (by norm_num)

/-- The exact threshold for the explicit Figure 6b family. -/
theorem sixB_iff {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun m => chance (figureSixB m) (walk (generator (figureSixB m) (g m))
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) ↔ FullTuned g := by
  apply packed_iff _ hg
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact ⟨0,extra hm,extra_out hm,dite_eq_left hm⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
