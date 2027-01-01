/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.SourceRate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate precision in the notation of the article

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Tuning

open ScalarModels
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ : ℕ → ℝ}

/-- Exact criterion in terms of the source's second formula: there
is no optimization of measurement times that compensates for a rate
outside the relative little-o window. -/
theorem criterion (h : family G N K L M) (w : (i : ℕ) → V i) (γ : ℕ → ℝ) :
    (∃ T : ℕ → ℝ, Tendsto (fun i => success (G i) (w i) (γ i) (T i)) atTop (𝓝 1)) ↔
    Tendsto (fun i => distance (N i) (K i) (M i) (γ i)) atTop (𝓝 0) := by
  have hs := necessary h w (case_two h w)
  rw [possible h w]
  constructor
  · intro he
    have hu := he.add hs
    rw [add_zero] at hu
    apply squeeze_zero' (Eventually.of_forall fun _ => by unfold distance; positivity) _ hu
    filter_upwards [h.2] with i hi
    obtain ⟨_,hk,hb,hm⟩ := hi
    exact (compare (by omega : 1 < N i) hk hm (γ i)).1
  intro he
  have hu := (he.const_mul 2).add hs
  rw [mul_zero,add_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold mismatch; positivity) _ hu
  filter_upwards [h.2] with i hi
  obtain ⟨_,hk,hb,hm⟩ := hi
  exact (compare (by omega : 1 < N i) hk hm (γ i)).2

/-- Optimizing the readout for asymptotic success does not enlarge
the set of working jumping rates. -/
theorem fixed_time (h : family G N K L M) (w : (i : ℕ) → V i) (γ : ℕ → ℝ) :
    Tendsto (fun i => success (G i) (w i) (γ i) (stop (N i))) atTop (𝓝 1) ↔
    Tendsto (fun i => distance (N i) (K i) (M i) (γ i)) atTop (𝓝 0) := by
  rw [← criterion h w γ,possible h w γ]
  exact ⟨necessary h w,sufficient h w⟩

/-- When does the simpler first formula actually work, whether or
not the degree has positive density? -/
theorem first_iff (h : family G N K L M) (w : (i : ℕ) → V i) :
    (∃ T : ℕ → ℝ, Tendsto (fun i => success (G i) (w i) (gammaC1 (K i)) (T i))
      atTop (𝓝 1)) ↔
    Tendsto (fun i => Real.sqrt (N i)*offset (N i) (K i) (M i)) atTop (𝓝 0) := by
  rw [criterion h w (fun i => gammaC1 (K i))]
  apply tendsto_congr'
  filter_upwards [h.2] with i hi
  obtain ⟨_,hk,hb,hm⟩ := hi
  exact first_distance (by omega) hk hm

end Tuning

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
