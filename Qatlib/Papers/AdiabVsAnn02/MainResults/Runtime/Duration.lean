/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Measurement
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Numerator
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential time suffices for the original interpolation and full measurement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- Unscaled adiabatic error numerator for the polynomial envelope
with exponent k. -/
def duration (q n k : ℕ) (A : ℝ) :=
  208*((q:ℝ)+2)^2*(n:ℝ)^(k*3+6)*exp (n*(3*A))

/-- A single polynomial upper bound on the execution cost after the
action exponential has been factored out. -/
theorem cost_at_minimum (hw : Wells q s θ φ) (hq : 3 ≤ q) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, 0 < allGap q n ∧
      Data.cost (allGap q n) ‖speed q n‖ ≤ duration q n k (instantonAction q s θ φ) := by
  obtain ⟨k,hk⟩ := Prefactor.symmetric_order hw hq
  refine ⟨k,?_⟩
  filter_upwards [hk,eventually_equal hq,eventually_ge_atTop 4] with n h he hn
  have hh := h.1.trans_eq he.1.symm
  exact ⟨(inverse_gap (by omega : 0 < n) hh).1,finite_cost hq hn hw.action_pos hh⟩

/-- For any tolerance and every larger physical duration the full
Schrödinger state follows its ground projection and reads the optimum. -/
theorem uniform_time (hw : Wells q s θ φ) (hq : 3 ≤ q) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ T : ℝ, duration q n k (instantonAction q s θ φ)/ε ≤ T →
        Tracks q n T ε ∧ success q n T ∈ Set.Icc (1-ε^2) 1 := by
  obtain ⟨k,hk⟩ := cost_at_minimum hw hq
  refine ⟨k,?_⟩
  filter_upwards [hk,eventually_ge_atTop 4] with n h hn
  intro ε hε T ht
  have hT : 0 < T := lt_of_lt_of_le (by unfold duration;positivity) ht
  exact tracks_and_reads hq hn h.1 hT (h.2.trans ((div_le_iff₀' hε).mp ht))

/-- Any fixed exponential rate strictly larger than three times S₀
suffices even for reciprocal uniform error and inverse-square failure. -/
theorem exponential (hw : Wells q s θ φ) (hq : 3 ≤ q)
    {r : ℝ} (hr : 3*instantonAction q s θ φ < r) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, exp (n*r) ≤ T →
      Tracks q n T (1/n) ∧ success q n T ∈ Set.Icc (1-(1/(n:ℝ))^2) 1 := by
  obtain ⟨k,hk⟩ := uniform_time hw hq
  have he := ActionRate.absorb le_rfl tendsto_const_nhds hr
    (208*((q:ℝ)+2)^2) (k*3+6+1)
  filter_upwards [hk,he,eventually_ge_atTop 1] with n h hv hn
  intro T hT
  apply h _ (by positivity) T
  apply le_trans _ (hv.trans hT)
  rw [duration,one_div,div_inv_eq_mul,pow_succ (n:ℝ) (k*3+6)]
  exact le_of_eq (by ring)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
