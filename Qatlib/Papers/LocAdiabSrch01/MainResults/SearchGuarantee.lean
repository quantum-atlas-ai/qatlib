/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchEndpoint
public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchOptimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Local adiabatic search with the original speed and error parameters

For every sufficiently small positive speed parameter the *same*
evolution realizes Eqs. (17)–(18), the target accuracy of Eq. (5),
and positive separation as in Eq. (20) of [RolandCerf2002]. The
finite duration retains the arctangent. Its leading coefficient in
Eq. (19) is a limit. Optimality compares the physical times of
solutions of the search Hamiltonian at a common measurement accuracy.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open GapSchedule Set Filter Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open scoped Matrix.Norms.L2Operator Topology

variable {ε : ℝ} {N : ℕ}

/-- Uniform small-speed guarantee. The raw clock, readout, pair
distinguishability and marked action refer to one physical run.
The explicit `1/512` cutoff is sufficient and independent of `N`. -/
theorem source_guarantee (hN : 1 < N) (hε : 0 < ε) (hsmall : ε ≤ 1/512) :
    let T := localAdiabaticTime ε N
    let σ := clock ε N
    let η := 1 - 4*ε^2
    0 < T ∧ σ 0 = 0 ∧ σ T = 1 ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt σ (localRate ε N (σ t)) t) ∧
    (∀ m : Fin N, 1-ε^2 ≤ BornProb (run m σ T) m) ∧ 0 < η ∧
    (∀ m n : Fin N, m ≠ n → η ≤ 1 - ‖QInner (run m σ T) (run n σ T)‖^2) ∧
    η * ((N:ℝ)-1) / (4 * Real.sqrt N) ≤ (∫ u in (0:ℝ)..T, σ u) ∧
    (∫ u in (0:ℝ)..T, σ u) = T/2 := by
  intro T σ η
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have ht := local_elapsed_time_pos hε hn
  have hc : Continuous σ := clock_continuous hε hn
  have hh (m : Fin N) := (run_solves m hc T).1
  have hi (m : Fin N) := (run_solves m hc T).2
  have hu (m : Fin N) : Normalized (run m σ T) := by
    apply (hh m).normalized (fun r _ => hermitian m (σ r)) _ (right_mem_Icc.mpr ht.le)
    rw [hi]
    exact normalized_uniform (by simp; omega)
  have hr (m : Fin N) := Endpoint.sharp_readout hN m hε hsmall
  have hs := readout_separates (v := fun m => run m σ T) hu (sq_nonneg ε) hr
  obtain ⟨h₀, h₁⟩ := elapsed_schedule_endpoints hε hn
  exact ⟨ht, (clock_on (left_mem_Icc.mpr ht.le)).trans h₀,
    (clock_on (right_mem_Icc.mpr ht.le)).trans h₁,
    fun _ hh => clock_rate hε hn hh, hr, by unfold η; nlinarith, hs,
    action_lower_bound (ψ := fun m => run m σ) hN ht.le hc.continuousOn
      (fun u _ => (clock_range hε hn u).1) hh hi hs,
    clock_action hε hn⟩

/-- The original asymptotic coefficient accompanies a uniform readout
guarantee at precisely that speed. Every alternative timing law with
the same readout criterion satisfies the finite-size necessary bound.
The lower bound is positive throughout this accuracy range. -/
theorem source_complexity (hε : 0 < ε) (hsmall : ε ≤ 1/512) :
    Tendsto (fun n : ℕ => localAdiabaticTime ε n / Real.sqrt n)
      atTop (𝓝 (Real.pi / (2*ε))) ∧
    ∀ n : ℕ, 1 < n →
      (∀ m : Fin n, 1-ε^2 ≤ BornProb (run m (clock ε n) (localAdiabaticTime ε n)) m) ∧
      ∀ (T : ℝ) (σ : ℝ → ℝ) (ψ : Fin n → ℝ → QState (Fin n)),
        0 ≤ T → (∀ u ∈ Ioo 0 T, σ u ∈ Icc (0:ℝ) 1) →
        (∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T) →
        (∀ m, ψ m 0 = Uniform (Fin n)) →
        (∀ m, 1-ε^2 ≤ BornProb (ψ m T) m) →
          (1-4*ε^2) * ((n:ℝ)-1) / (4 * Real.sqrt n) ≤ T := by
  refine ⟨(runtime_ratios hε).1, fun n hn => ⟨fun m => Endpoint.sharp_readout hn m hε hsmall, ?_⟩⟩
  intro T σ ψ ht hs hψ hi hr
  exact readout_time hn ht hs hψ hi (sq_nonneg ε) hr

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
