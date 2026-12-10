/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.SimpleGraphSurvival
public import Qatlib.Papers.StarCut22.FixedCenters

@[expose] public section

/-!
# The small-quotient event for a star trial

Theorem 2.2 of [ApersEtAl22] bounds the number of quotient vertices.
It suffices that the sampled center cap holds and every vertex has
a sampled neighbor. The same event controls the quotient size for
every choice of a legal adjacent center.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Papers.StarCut22.FixedCenters
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem center_card_is_count (ω : V → Bool) :
    ((sampledCenters ω).card : ℝ) = sampledCount Finset.univ ω := by
  simp only [sampledCenters, sampledCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

omit [DecidableEq V] in
/-- The quotient of any legal choice has exactly the sampled center
count when every vertex has at least one available sampled neighbor. -/
theorem quotient_count_eq_centers {G : SimpleGraph V} [DecidableRel G.Adj]
    (ω : V → Bool) (pick : (v : V) → ↥(centerOptions (starNeighbors G) ω v))
    (hneighbors : ∀ v, 0 < sampledCount (starNeighbors G v) ω) :
    (representatives (assignmentOfChoices (G := G) (starNeighbors G)
      (fun v u => by simp [starNeighbors]) ω pick)).card = (sampledCenters ω).card := by
  classical
  let a := assignmentOfChoices (G := G) (starNeighbors G)
    (fun v u => by simp [starNeighbors]) ω pick
  change (representatives a).card = a.centers.card
  rw [supervertex_count]
  have hz : unattachedVertices a = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have hs : ∃ u ∈ starNeighbors G v, ω u = true := by
      by_contra! hnone
      have heq : sampledCount (starNeighbors G v) ω = 0 := by
        unfold sampledCount
        exact Finset.sum_eq_zero (fun u hu => by simp [hnone u hu])
      exact (hneighbors v).ne' heq
    obtain ⟨u, hu, hw⟩ := hs
    exact h.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) (by simpa [starNeighbors] using hu)
  simp [hz]

/-- The two size tests succeed with the inverse-fourth-power failure
bound of Theorem 2.2. The high minimum expected degree assumption
implies the same density bound for the full vertex set. -/
theorem small_quotient_draw (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (U : V → Finset V)
    (hn : 2 ≤ Fintype.card V)
    (hdensity : ∀ v, 1200 * Real.log (Fintype.card V : ℝ) ≤ p * (U v).card) :
    1 - ((Fintype.card V : ℝ)^4)⁻¹ ≤ eventMass (centerSample p h₀ h₁)
      (fun ω => ((sampledCenters ω).card : ℝ) ≤ 2 * p * Fintype.card V ∧
        ∀ v, 0 < sampledCount (U v) ω) := by
  let n := (Fintype.card V : ℝ)
  let P : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (V → Bool) := centerSample p h₀ h₁
  let big (ω : V → Bool) := 2 * p * n < ((sampledCenters ω).card : ℝ)
  let missing (v : V) (ω : V → Bool) := sampledCount (U v) ω ≤ 0
  have hn' : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hnpos : 0 < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hexp : Real.exp (-6 * Real.log n) = (n^6)⁻¹ := by
    rw [show (-6 : ℝ) * Real.log n = -(6 * Real.log n) by ring, Real.exp_neg,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnpos]
  have hμ : 1200 * Real.log n ≤ p * n := by
    have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hV
    have hcap : ((U v).card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_univ (U v)
    exact (hdensity v).trans (mul_le_mul_of_nonneg_left hcap h₀)
  have hbig : eventMass P big ≤ (n^6)⁻¹ := by
    have htail := center_count_doubles p h₀ h₁ (Finset.univ : Finset V)
    refine le_trans ?_ (htail.trans ?_)
    · apply eventMass_mono
      intro ω hw
      have hw' : 2 * p * n ≤ ((sampledCenters ω).card : ℝ) := hw.le
      simpa only [Finset.card_univ, n, ← center_card_is_count] using hw'
    · rw [← hexp]
      apply Real.exp_le_exp.mpr
      simp only [Finset.card_univ, ← show n = Fintype.card V from rfl]
      linarith only [hμ, hlog]
  have hmiss (v : V) : eventMass P (missing v) ≤ (n^6)⁻¹ := by
    have hthreshold : (0 : ℝ) ≤ (9/10) * p * (U v).card := by positivity
    refine (eventMass_mono P (E := missing v) (F := fun ω => sampledCount (U v) ω ≤ (9/10)*p*(U v).card)
      (fun ω hw => hw.trans hthreshold)).trans ((center_count_below_ninety p h₀ h₁ (U v)).trans ?_)
    rw [← hexp]
    exact Real.exp_le_exp.mpr (by linarith only [hdensity v])
  have hsome : eventMass P (fun ω => ∃ v, missing v ω) ≤ n * (n^6)⁻¹ := by
    refine (finite_union_mass P missing).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n] using
      (Finset.sum_le_sum (fun v _ => hmiss v) : ∑ v, eventMass P (missing v) ≤ ∑ _ : V, (n^6)⁻¹)
  have hsum := event_complement P (fun ω => big ω ∨ ∃ v, missing v ω)
  have hbad := (eventMass_or_le P big (fun ω => ∃ v, missing v ω)).trans (add_le_add hbig hsome)
  have hc : (n^6)⁻¹ + n * (n^6)⁻¹ ≤ (n^4)⁻¹ := by
    have hpow : n^6 = (n^4) * n^2 := by ring
    rw [hpow]
    field_simp [hnpos.ne']
    nlinarith only [hn', mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ n+1 by linarith)]
  refine (show 1 - (n^4)⁻¹ ≤ eventMass P (fun ω => ¬(big ω ∨ ∃ v, missing v ω)) by
    linarith only [hsum, hbad, hc]).trans ?_
  apply eventMass_mono P
  intro ω hω
  simpa [big, missing, n] using hω

end Qatlib.Papers.StarCut22.MainResults
