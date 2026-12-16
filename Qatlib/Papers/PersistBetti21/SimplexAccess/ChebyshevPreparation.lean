/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SimplicialOps.SimplexState.CoherentFiltering
public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.FixedPoint.OptimalFixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Chebyshev preparation of the direct legal-simplex state

For Section 5 of the [persistent Betti number algorithm](https://arxiv.org/abs/2111.00433v2),
the pinned Chebyshev schedule acts on the actual finite face projector. A known positive
density lower bound determines the word. The source-phase identity and reversible
membership phases account for its access costs in the exact-oracle model.
-/

@[expose] public section

namespace Qatlib.Papers.PersistBetti21.SimplexAccess

open Matrix Finset
open Qatlib.Concepts.SimplicialOps.SimplexState
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch

noncomputable section

/-- A supplied exact Dicke preparation implements the source phase using one forward
and one adjoint preparation call and a phase about the empty occupancy label. -/
theorem dicke_source_phase {n w : ℕ} (A : Matrix (Label n) (Label n) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Label n) ℂ)
    (hD : A *ᵥ Ket (∅ : Label n) = dickeState n w) (α : ℝ) :
    fullStateReflection (dickeState n w) α =
      A * fullStateReflection (Ket (∅ : Label n)) α * Aᴴ := by
  rw [← hD, prepared_reflection _ _ hA]

/-- The public phase schedule run on Dicke amplitudes with the finite face projector. -/
def amplifiedState {n : ℕ} (K : ComplexOn n) (w : ℕ) (lower δ : ℝ) : QState (Label n) :=
  markedWordMatrix (membershipProjector K w) (dickeState n w)
    (publicIterateCount lower δ) δ *ᵥ dickeState n w

/-- The charged access cost of the chosen Chebyshev word, including its initial
Dicke preparation and the final membership query that writes the flag. -/
def chebyshevAccessCost (lower δ : ℝ) (prep query phase : ℕ) : ℕ :=
  flaggedAccessCost (publicIterateCount lower δ) prep query phase

/-- A single universal constant bounds both paid access counts, including startup and
readout, across all promised lower bounds and failure amplitudes in the open unit interval. -/
theorem flagged_access_count_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ lower δ : ℝ, 0 < lower → lower < 1 → 0 < δ → δ < 1 →
      let l := publicIterateCount lower δ
      ((2 * l + 1 : ℕ) : ℝ) ≤ C * Real.log (2 / δ) / Real.sqrt lower := by
  obtain ⟨C, hC, hb⟩ := accessCountOBound
  refine ⟨C + 2, by positivity, ?_⟩
  intro lower δ h0 h1 hd hu
  have hp := (hb lower δ h0 h1 hd hu).2.1
  change (wordPreparationCount (publicIterateCount lower δ) : ℝ) ≤ _ at hp
  rw [wordPreparationCount_eq] at hp
  have hs : 0 < Real.sqrt lower := Real.sqrt_pos.2 h0
  have hs' : Real.sqrt lower ≤ 1 := by simpa using Real.sqrt_le_sqrt h1.le
  have hlog : 1 / 2 ≤ Real.log (2 / δ) := by
    have htwo : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hd).2 (by linarith)
    exact (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) htwo)
  have hone : 1 ≤ 2 * Real.log (2 / δ) / Real.sqrt lower :=
    (le_div_iff₀ hs).2 (by linarith)
  push_cast at hp ⊢
  rw [add_mul, add_div]
  linarith

/-- After the Chebyshev word, the legal branch is still a scalar multiple of the exact
uniform face state. The true-flag probability is its squared scalar magnitude and is
at least `1 - δ²`. The complete amplified data state has unit Euclidean norm. -/
theorem amplified_branch {n w : ℕ} {K : ComplexOn n} (h : (faceLayer K w).Nonempty)
    {lower δ : ℝ} (h0 : 0 < lower) (hl : lower ≤ density K w)
    (hd : 0 < δ) (hu : δ < 1) :
    let s := amplifiedState K w lower δ
    Normalized s ∧ ∃ c : ℂ, membershipProjector K w *ᵥ s = c • faceState K w ∧
      1 - δ ^ 2 ≤ ‖c‖ ^ 2 := by
  let P := membershipProjector K w
  let d := dickeState n w
  let l := publicIterateCount lower δ
  have hP : IsOrthogonalProjector P := membershipProjector_orthogonal K w
  have hn : Normalized d :=
    uniformOn_normalized (h.mono (filter_subset _ _))
  have hU := markedWord_unitary P d hP hn l δ
  have hv := markedPhaseWord_frame P d hP hn (publicPhases l δ)
  -- The projector kills the residual component in the polynomial frame.
  have he : ∃ c : ℂ, P *ᵥ amplifiedState K w lower δ = c • faceState K w := by
    change ∃ c : ℂ, P *ᵥ (markedPhaseWord P d (publicPhases l δ) *ᵥ d) = _
    rw [hv]
    unfold polynomialFrame
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      projector_bad P d hP, projector_good P d hP, smul_zero, zero_add]
    rw [show P *ᵥ d = _ from project_dickeState h, smul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := he
  refine ⟨normalized_applyGate hU hn, c, hc, ?_⟩
  have hm : goodMass P d = density K w := dicke_membership_mass h
  have hp := markedWord_uniform_guarantee P d hP hn lower δ h0 hd hu
    (hm.symm ▸ hl)
  change 1 - δ ^ 2 ≤ MeasureProb (P *ᵥ amplifiedState K w lower δ) univ at hp
  have hface : Normalized (faceState K w) := uniformOn_normalized h
  rwa [hc, measureProb_smul, measureProb_univ hface, mul_one] at hp

/-- A Chebyshev iterate uses the shared membership phase and the source phase
about the Dicke vector. -/
theorem chebyshev_iterate_eq {n : ℕ} (K : ComplexOn n) (w : ℕ) (α β : ℝ) :
    markedIterate (membershipProjector K w) (dickeState n w) α β =
      -(fullStateReflection (dickeState n w) α * membershipPhase K w β) := rfl

/-- The flagged Chebyshev preparation has phase-aligned Euclidean error at most
`√2 · δ` and trace distance at most `δ` from the legal uniform target. -/
theorem chebyshev_preparation_error {n w : ℕ} {K : ComplexOn n}
    (h : (faceLayer K w).Nonempty) {lower δ : ℝ} (h0 : 0 < lower) (hl : lower ≤ density K w)
    (hd : 0 < δ) (hu : δ < 1) :
    let u := flaggedState K w (amplifiedState K w lower δ)
    let g := flaggedState K w (faceState K w)
    Normalized u ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧
        ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Label n × Bool)) - WithLp.toLp 2 (z • g)‖
          ≤ Real.sqrt 2 * δ) ∧
      (outerProduct g - outerProduct u).traceNorm / 2 ≤ δ := by
  obtain ⟨hs, c, hc, hp⟩ := amplified_branch h h0 hl hd hu
  exact flagged_preparation_error h hs hc hp hd hu

end
end Qatlib.Papers.PersistBetti21.SimplexAccess
