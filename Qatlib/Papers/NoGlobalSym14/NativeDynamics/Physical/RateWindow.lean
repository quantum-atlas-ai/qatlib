/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.RateOverlap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessary and sufficient precision for asymptotically perfect search

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Tuning



/-- Finite version of the necessary rate condition. The bound allows
an arbitrary real observation time. -/
theorem necessary_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k l m : ℕ} (h : G.IsSRGWith n k l m)
    (hn : 16 ≤ n) (hk : 0 < k) (hb : k+1 < n) (hm : 0 < m)
    (w : V) (γ t : ℝ) (hp : 1/4 ≤ success G w γ t) :
    mismatch n k m γ ≤ 4*(3*(ρ n + miss G w γ t) + 2*ρ k) := by
  have he : ρ n ≤ 1/4 := by
    have h₀ : (16:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 4 ≤ Real.sqrt n := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n), Real.sqrt_nonneg (n:ℝ)]
    rw [ρ,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₁
  have ha : 1/2 ≤ ‖run G w γ t w‖ := by
    rw [laplacian h] at hp
    change 1/4 ≤ ‖run G w γ t w‖^2 at hp
    nlinarith only [hp,norm_nonneg (run G w γ t w)]
  have hh := (test h hk hb hm w γ t).trans (returns h hk hb hm w γ t ha)
  have hd : 0 ≤ mismatch n k m γ := by unfold mismatch; positivity
  linarith only [hh,mul_le_mul_of_nonneg_left
    (show 1/4 ≤ ‖run G w γ t w‖ - ρ n by linarith) hd]

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ : ℕ → ℝ}

/-- Convergence of the actual hit probability to one forces the
relative rate error to be little-o of the inverse square root of N. -/
theorem necessary (h : family G N K L M) (w : (i : ℕ) → V i)
    (hp : Tendsto (fun i => success (G i) (w i) (γ i) (T i)) atTop (𝓝 1)) :
    Tendsto (fun i => mismatch (N i) (K i) (M i) (γ i)) atTop (𝓝 0) := by
  have hm : Tendsto (fun i => miss (G i) (w i) (γ i) (T i)) atTop (𝓝 0) := by
    simpa [miss] using (hp.const_sub 1).sqrt
  have hb := ((((rho_limit.comp h.1).add hm).const_mul 3).add
    ((rho_limit.comp (degree_limit h)).const_mul 2)).const_mul 4
  simp only [add_zero,mul_zero] at hb
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold mismatch; positivity) _ hb
  filter_upwards [h.1.eventually (eventually_ge_atTop 16),h.2,
    hp.eventually (le_mem_nhds (show 1/4 < (1:ℝ) by norm_num))] with i hn hi hq
  exact necessary_bound hi.1 hn hi.2.1 hi.2.2.1 hi.2.2.2 (w i) _ _ hq

/-- Conversely, that precision already suffices at the standard time. -/
theorem sufficient (h : family G N K L M) (w : (i : ℕ) → V i)
    (he : Tendsto (fun i => mismatch (N i) (K i) (M i) (γ i)) atTop (𝓝 0)) :
    Tendsto (fun i => success (G i) (w i) (γ i) (stop (N i))) atTop (𝓝 1) := by
  apply family_success h w
  simpa only [loss,mismatch,mul_assoc,mul_zero,add_zero,Function.comp_apply] using
    ((rho_limit.comp (degree_limit h)).const_mul 2).add (he.const_mul 2)

/-- A complete rate criterion even with individually optimized times. -/
theorem possible (h : family G N K L M) (w : (i : ℕ) → V i) (γ : ℕ → ℝ) :
    (∃ T : ℕ → ℝ, Tendsto (fun i => success (G i) (w i) (γ i) (T i)) atTop (𝓝 1)) ↔
    Tendsto (fun i => mismatch (N i) (K i) (M i) (γ i)) atTop (𝓝 0) :=
  ⟨fun ⟨_,hp⟩ => necessary h w hp,fun he => ⟨fun i => stop (N i),sufficient h w he⟩⟩

end Tuning

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
