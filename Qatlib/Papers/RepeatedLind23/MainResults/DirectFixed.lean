/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectBounded

@[expose] public section

/-!
# The original collision count and prescribed fixed-pass families

In the fixed-pass case we specify separately which ideal repeated maps
are already accurate at that count. The compiler does not assume that
a nonzero approximation error disappears as the requested error shrinks.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

variable {n : ℕ} {t ε : ℝ}

private theorem log_component (hm : 0 < m) (a : Terms D L) (v : ∀ i, Terms D (K i))
    (ω : Fin m → ℝ) (ht : 0 < t) (n : ℕ) (ε : ℝ) :
    m * (n : ℝ) * qsvtLogFactor ε ≤ printed hm a v ω n t ε := by
  let i : Fin m := ⟨0,hm⟩
  unfold printed printedQueryBound
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
  have h₁ := coefficientMass_nonneg a.coeff
  have h₂ := interaction_nonneg (v i)
  exact le_add_of_nonneg_left (by positivity)

/-- At fixed physical parameters the original count for half the error
budget already gives (45) at all sufficiently small positive errors. -/
theorem original_count {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r →
      let n := count hm G (fun i => (v i).op) ω t ε
      0 < n ∧ ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
        Runs G a v p ω n t ε (degrees a v ω n t ε) w u ∧
          (work n w : ℝ) ≤ 4005 * m * n * qsvtLogFactor ε ∧
          (work n w : ℝ) ≤ 4005 * printed hm a v ω n t ε := by
  have hc := Thermal.cost_nonneg hm G (fun i => (v i).op) ω
  refine ⟨_,threshold_pos hm ht hc (maximum hm a v ω),?_⟩
  intro ε he hs n
  obtain ⟨hn,hτ,hL,hk,hB⟩ := threshold_spec ht hc hm he hs
  obtain ⟨_,w,u,hw⟩ := schedule hm a ha v p ω h hp ht he (accuracy_range he hL) (le_refl n)
  have hb := bounded_work hm hn he hL hk (bounded_lists hm a v ω hn ht hτ) hB hw
  refine ⟨hn,w,u,hw,hb,hb.trans ?_⟩
  change 4005 * m * (n : ℝ) * qsvtLogFactor ε ≤ _
  linarith only [log_component hm a v ω ht n ε]

/-- With fixed bath and pass counts, the precision threshold is uniform for
all normalized durations bounded by `B`. This includes weakly coupled families
with bounded free and interaction lists. The ideal channel error is explicit. -/
theorem fixed_passes (hm : 0 < m) (hn : 0 < n) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {D L : ℕ} {K : Fin m → ℕ} {G : GKSL D} (a : Terms D L), a.op = G.ham →
        ∀ (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
        ∀ t ε : ℝ, 0 < t → 0 < ε → ε ≤ r → Bounded a v ω n t B →
          correspondenceError G (Thermal.baths G.ham (fun i => (v i).op) ω t n)
            (fun i => Thermal.state (p i)) t n ≤ ε/2 →
          ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
            Runs G a v p ω n t ε (degrees a v ω n t ε) w u ∧
            (work n w : ℝ) ≤ 4005 * m * n * qsvtLogFactor ε := by
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨_,threshold_pos hm hn' (le_refl 0) B,?_⟩
  intro D L K G a ha v p ω hp t ε ht he hr hs hc
  obtain ⟨_,_,hL,hk,hB⟩ := threshold_spec hn' (le_refl 0) hm he hr
  have hq : Thermal.rounds n 0 (ε/2) = n := by simp [Thermal.rounds]
  rw [hq] at hk
  obtain ⟨w,u,hw⟩ := run hm a ha v p ω hp ht he hn hc (degrees a v ω n t ε)
    (fun _ => cutoff_sufficient hm hn he (accuracy_range he hL) _)
  exact ⟨w,u,hw,bounded_work hm hn he hL hk hs hB hw⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
