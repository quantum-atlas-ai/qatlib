/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.CircuitLang.XorOracle
public import Qatlib.Papers.QWeakness97.MainResults.PermCoupling
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability

@[expose] public section

/-!
# Forward bit queries to permutation oracles

Section 2 and Theorem 3.6 of [BennettEtAl1997] use a Boolean oracle on encoded
pairs `(x, i)` to read the `i`th bit of the forward permutation at `x`.
Its reversible action updates the answer bit and preserves address and workspace.
The permutation hybrid telescope applies to these lifted actions and charges
mass only on addresses decoding to changed forward values. At two fixed
endpoints with opposite inverse labels, a sufficiently small charge prevents
the same readout from meeting bounded error at both endpoints.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QWeakness97.MainResults

open Qatlib.Concepts.CircuitLang.XorOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.QWeakness97.MainResults
open Qatlib.Papers.QWeakness97.MainResults.PermCoupling
open scoped BigOperators Classical

/-- Read a forward output bit. Addresses outside the decoded pair domain have a fixed answer. -/
def permutationBit {n a : ℕ} (decode : Addr a → Option (Addr n × Fin n))
    (π : Equiv.Perm (Addr n)) (q : Addr a) : Bool :=
  match decode q with
  | none => false
  | some (x, i) => π x i

/-- On a correctly encoded pair, the Boolean query reads exactly the requested forward bit. -/
theorem permutation_bit_of_decode {n a : ℕ} (decode : Addr a → Option (Addr n × Fin n))
    (π : Equiv.Perm (Addr n)) {q : Addr a} {x : Addr n} {i : Fin n}
    (h : decode q = some (x, i)) : permutationBit decode π q = π x i := by
  simp [permutationBit, h]

/-- The in-place action on the full register implements the answer-bit XOR involution. -/
def bitQueryPerm {a w : ℕ} (f : Addr a → Bool) : Equiv.Perm (OReg a w) :=
  (xorInto_inv (w := w) f).toPerm _

/-- The lifted permutation acts on every amplitude exactly as the standard XOR matrix. -/
theorem perm_act_bit_query_perm {a w : ℕ} (f : Addr a → Bool) (ψ : QState (OReg a w)) :
    permAct (bitQueryPerm f) ψ = ApplyGate (xorOracle f) ψ := by
  funext q
  exact (applyGate_permMatrix (xorInto_inv f) ψ q).symm

/-- The set of register states whose decoded input belongs to the forward edit scope. -/
def permutationQueryScope {n a w : ℕ} (decode : Addr a → Option (Addr n × Fin n))
    (S : Finset (Addr n)) : Finset (OReg a w) :=
  Finset.univ.filter fun q => (decode q.1).any fun p => decide (p.1 ∈ S)

/-- Queries outside the forward disagreement scope have identical register actions. -/
theorem bit_query_disagreement_subset {n a w : ℕ}
    (decode : Addr a → Option (Addr n × Fin n)) (π σ : Equiv.Perm (Addr n)) :
    differSet (bitQueryPerm (w := w) (permutationBit decode π))
      (bitQueryPerm (permutationBit decode σ)) ⊆ permutationQueryScope decode (differSet π σ) := by
  intro q hq
  have hne := (Finset.mem_filter.mp hq).2
  simp only [permutationQueryScope, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : decode q.1 with
  | none => exact (hne (by simp [bitQueryPerm, xorInto, permutationBit, h])).elim
  | some p =>
    have hp : π p.1 ≠ σ p.1 := by
      intro he
      exact hne (by simp [bitQueryPerm, xorInto, permutationBit, h, he])
    simp [differSet, hp]

/-- Execute scheduled standard XOR queries, each followed by a fixed mixing gate. -/
noncomputable def permutationBitRun {n a w : ℕ}
    (decode : Addr a → Option (Addr n × Fin n)) (o : ℕ → Equiv.Perm (Addr n))
    (U : ℕ → Matrix (OReg a w) (OReg a w) ℂ) (ψ : QState (OReg a w)) :
    ℕ → QState (OReg a w)
  | 0 => ψ
  | k + 1 => ApplyGate (U k)
      (ApplyGate (xorOracle (permutationBit decode (o k))) (permutationBitRun decode o U ψ k))

/-- The actual XOR schedule agrees at every step with its lifted permutation run. -/
theorem permutation_bit_run_eq_oracle_run {n a w : ℕ}
    (decode : Addr a → Option (Addr n × Fin n)) (o : ℕ → Equiv.Perm (Addr n))
    (U : ℕ → Matrix (OReg a w) (OReg a w) ℂ) (ψ : QState (OReg a w)) (T : ℕ) :
    permutationBitRun decode o U ψ T =
      oracleRun (fun k => bitQueryPerm (permutationBit decode (o k))) U ψ T := by
  induction T with
  | zero => rfl
  | succ k ih => rw [permutationBitRun, oracleRun, perm_act_bit_query_perm, ih]

/-- The bit-query hybrid charges only mass on addresses whose forward input was edited. -/
theorem permutation_bit_run_hybrid {n a w : ℕ}
    (decode : Addr a → Option (Addr n × Fin n)) (o : ℕ → Equiv.Perm (Addr n))
    (σ : Equiv.Perm (Addr n)) (U : ℕ → Matrix (OReg a w) (OReg a w) ℂ)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (OReg a w) ℂ) (ψ : QState (OReg a w)) (T : ℕ) :
    ‖toEuclidean_fromVec
      (permutationBitRun decode o U ψ T - permutationBitRun decode (fun _ => σ) U ψ T)‖ ≤
      ∑ k ∈ Finset.range T, 2 * Real.sqrt
        (MeasureProb (permutationBitRun decode o U ψ k)
          (permutationQueryScope decode (differSet (o k) σ))) := by
  simp only [permutation_bit_run_eq_oracle_run]
  refine (hybDist _ _ U hU ψ T).trans (Finset.sum_le_sum fun k _ => ?_)
  let p := bitQueryPerm (w := w) (permutationBit decode (o k))
  let q := bitQueryPerm (w := w) (permutationBit decode σ)
  let φ := oracleRun (fun j => bitQueryPerm (permutationBit decode (o j))) U ψ k
  have h := (permDiff_le p q φ).trans (mul_le_mul_of_nonneg_left
    (Qatlib.Foundations.BornMetrics.EventProbability.measureProb_mono φ
      (bit_query_disagreement_subset decode (o k) σ)) (by norm_num : (0 : ℝ) ≤ 4))
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at hs
  simpa [EuclideanSpace.norm_eq, toEuclidean_fromVec] using hs

/-- The probability gap on a common readout event is bounded by the full Born L1 distance. -/
private theorem event_gap_le {I : Type} [Fintype I] (u v : QState I) (S : Finset I) :
    |MeasureProb u S - MeasureProb v S| ≤ bornL1Dist u v := by
  unfold MeasureProb bornL1Dist
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => abs_nonneg _)

/-- Two fixed endpoints with opposite inverse labels cannot both attain bounded error when
the reference query charges bound their state distance strictly below one sixth. -/
theorem fixed_endpoints_not_both_bounded_error {n a w : ℕ}
    (decode : Addr a → Option (Addr n × Fin n)) (π σ : Equiv.Perm (Addr n))
    (U : ℕ → Matrix (OReg a w) (OReg a w) ℂ)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (ψ : QState (OReg a w)) (hψ : Normalized ψ) (T : ℕ)
    (y : Addr n) (i : Fin n) (hyπ : π.symm y i = true) (hyσ : σ.symm y i = false)
    (S : Finset (OReg a w))
    (hcharge : (∑ k ∈ Finset.range T, 2 * Real.sqrt
      (MeasureProb (permutationBitRun decode (fun _ => π) U ψ k)
        (permutationQueryScope decode (differSet π σ)))) < 1 / 6) :
    (π.symm y i = true ∧ MeasureProb (permutationBitRun decode (fun _ => π) U ψ T) S < 2 / 3) ∨
    (σ.symm y i = false ∧ 1 / 3 < MeasureProb (permutationBitRun decode (fun _ => σ) U ψ T) S) := by
  let u := permutationBitRun decode (fun _ => π) U ψ T
  let v := permutationBitRun decode (fun _ => σ) U ψ T
  have hnorm (τ : Equiv.Perm (Addr n)) :
      Normalized (permutationBitRun decode (fun _ => τ) U ψ T) := by
    rw [permutation_bit_run_eq_oracle_run]
    simpa only [Normalized, BornProb] using
      (mass_oracleRun (fun _ => bitQueryPerm (permutationBit decode τ)) U hU ψ T).trans hψ
  have hdist : euclidDist u v < 1 / 6 := by
    have h := (permutation_bit_run_hybrid decode (fun _ => π) σ U hU ψ T).trans_lt hcharge
    simpa [euclidDist, EuclideanSpace.norm_eq, toEuclidean_fromVec, u, v] using h
  have hgap := (event_gap_le u v S).trans (bornL1Dist_le_two_euclid u v (hnorm π) (hnorm σ))
  by_cases hp : MeasureProb u S < 2 / 3
  · exact Or.inl ⟨hyπ, hp⟩
  · exact Or.inr ⟨hyσ, by linarith [le_abs_self (MeasureProb u S - MeasureProb v S)]⟩

end Qatlib.Papers.QWeakness97.MainResults
