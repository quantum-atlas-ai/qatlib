/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.InterruptMin.SearchJoint
public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.InterruptMin.SearchBoundary
public import Mathlib.Data.Nat.Sqrt

/-!
# A verified search window for a Boolean oracle

On a nonempty finite address space, sample a Grover iteration count uniformly from a window
depending only on the space size. Use the Boolean XOR oracle with a minus ancilla for search,
then query the measured address with a fresh false answer bit. One such attempt misses with
probability at most three quarters whenever a mark exists, including at full marked density.
The query model counts the search and verification calls. It assumes uniform window sampling
and state preparation and makes no claim about their native gate costs.

The single-window estimate uses the randomized iteration analysis of [BoyerEtAl1998].
-/

@[expose] public section

open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.UnknownCount
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

namespace Qatlib.Concepts.SearchStopping.NoMarkDecision

variable {I : Type*} [Fintype I]

/-- The marked addresses of a Boolean oracle, used in its probability analysis. -/
def markedSupport (f : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => f i = true)

/-- Membership in the marked support is equivalent to a positive oracle answer. -/
@[simp] theorem mem_markedSupport (f : I → Bool) (i : I) :
    i ∈ markedSupport f ↔ f i = true := by
  simp [markedSupport]

variable [DecidableEq I]

/-- One reversible verification query on a clean answer bit reads the actual mark. -/
theorem verify_state_eq_ket (f : I → Bool) (i : I) :
    VerifyState f i = Ket (i, f i) := by
  rw [VerifyState, run_query_bitOracleOn_ket, Bool.false_xor]

/-- The width of the uniform iteration window, strictly greater than the square root of the
domain size. A trial with iteration count below this width can afford its final verification. -/
def windowWidth (N : ℕ) : ℕ := N.sqrt + 1

/-- The width lies between the square root of the domain size and that square root plus one. -/
theorem window_width_bounds (N : ℕ) :
    Real.sqrt N ≤ (windowWidth N : ℝ) ∧ (windowWidth N : ℝ) ≤ Real.sqrt N + 1 := by
  have hlo : ((N.sqrt : ℝ) ^ 2) ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hhi : (N : ℝ) < ((N.sqrt : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' N
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have hn := Real.sqrt_nonneg (N : ℝ)
  simp only [windowWidth, Nat.cast_add, Nat.cast_one]
  have hsqrt : (N.sqrt : ℝ) ≤ Real.sqrt N := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) hn).mp
    rwa [hs]
  have hwidth : Real.sqrt N < (N.sqrt : ℝ) + 1 := by
    apply (sq_lt_sq₀ hn (by positivity)).mp
    rwa [hs]
  exact ⟨hwidth.le, add_le_add hsqrt le_rfl⟩

/-- Joint probability of the sampled iteration count and the verified optional address. -/
noncomputable def verifiedTrialMass (f : I → Bool) (m : ℕ) (x : Fin m × Option I) : ℝ :=
  AttemptMass (markedSupport f) m x

/-- The trial law is the Born mass of the actual bit-query circuit and its one-query
verification, averaged over the iteration window. -/
theorem verified_trial_mass_eq_born (f : I → Bool) (m : ℕ) (j : Fin m) (o : Option I) :
    verifiedTrialMass f m (j, o) =
      (let ψ := Run (BitOracleOn f) (LiftCircuit (SearchCircuit I j.val))
          (WithMinus (Uniform I))
       match o with
       | none => ∑ i, (∑ b : Bool, BornProb ψ (i, b)) * BornProb (VerifyState f i) (i, false)
       | some i => (∑ b : Bool, BornProb ψ (i, b)) * BornProb (VerifyState f i) (i, true)) / m := by
  have hf : (fun i => decide (i ∈ markedSupport f)) = f := by
    funext i
    simp
  cases o with
  | none =>
    simp only [verifiedTrialMass, AttemptMass, CheckedRejectMass, CheckedSearchState, hf]
  | some i =>
    simp only [verifiedTrialMass, AttemptMass, CheckedOutputMass,
      CheckedSearchState, hf]

/-- Every trial uses one Boolean query per Grover iteration and one for verification. -/
theorem verified_trial_queries (hI : 0 < Fintype.card I) (f : I → Bool) (j : ℕ) :
    QueryCount (LiftCircuit (SearchCircuit I j)) +
        QueryCount ([Step.query] : Circuit (I × Bool)) = j + 1 :=
  (search_checked_attempt hI (markedSupport f) j).1

/-- The single-window rejection probability is at most three quarters for every oracle with a
marked address, using the same width regardless of the marked count. -/
theorem window_rejection_le (hI : 0 < Fintype.card I) (f : I → Bool)
    (hex : ∃ i, f i = true) :
    CheckedFailure (markedSupport f) (windowWidth (Fintype.card I)) ≤ 3 / 4 := by
  let A := markedSupport f
  let m := windowWidth (Fintype.card I)
  have hm : 0 < m := Nat.succ_pos _
  have hA : 0 < A.card := by
    obtain ⟨i, hi⟩ := hex
    exact Finset.card_pos.mpr ⟨i, (mem_markedSupport f i).mpr hi⟩
  rcases lt_or_eq_of_le (Finset.card_le_univ A) with hp | hfull
  · obtain ⟨θ, hθ, hθ', hd, hsin⟩ := search_principal_angle A hA hp
    have hsize := (search_integer_cap _ _ hA hp θ hθ hθ' hd).2
    have hquarter := (search_randomized_angle hI A θ hd hsin m hm).2.2
      (hsize.trans (window_width_bounds _).1)
    have h := search_checked_random_attempt hI A m hm
    linarith [h.1, h.2.1]
  · have heq := (Finset.card_eq_iff_eq_univ A).mp hfull
    change CheckedFailure A m ≤ _
    rw [heq, (search_univ_failure hI m hm).2]
    norm_num

end Qatlib.Concepts.SearchStopping.NoMarkDecision
