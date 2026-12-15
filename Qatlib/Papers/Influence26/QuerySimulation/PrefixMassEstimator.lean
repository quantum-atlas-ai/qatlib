/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.Influence26.QuerySimulation.OracleCompletion
public import Qatlib.Papers.Influence26.QuerySimulation.HeavyAddressSearch
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic

/-!
# Estimating fixed-prefix query weight by measuring a random query input

[BlancDocterStrassleTan2026], Proposition 10.6. Choose a fair-marginal completion seed
and a query position independently and uniformly. Run the original circuit up to that
query, and measure its address register in the computational basis. Multiplying the
prefix-hit indicator by the number of queries estimates total visitation weight.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.PrefixEstimator
open Qatlib.Papers.Influence26 (Cube)
open Qatlib.Papers.Influence26
open QueryWeights
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

/-- Truncate just before the zero-indexed kth query. With fewer queries the whole word is kept. -/
def beforeQuery {I : Type} : Circuit I → ℕ → Circuit I
  | [],_ => []
  | .gate U :: C,k => .gate U :: beforeQuery C k
  | .query :: _,0 => []
  | .query :: C,k+1 => .query :: beforeQuery C k

/-- Truncation preserves the unitary gate condition. -/
theorem before_query_unitary {I : Type} [Fintype I] [DecidableEq I] (C : Circuit I)
    (hc : IsUnitaryCircuit C) (k : ℕ) : IsUnitaryCircuit (beforeQuery C k) := by
  induction C generalizing k with
  | nil => simp [beforeQuery]
  | cons op C ih =>
    cases op with
    | gate U =>
      obtain ⟨hu,ht⟩ := (isUnitaryCircuit_gate U C).mp hc
      exact (isUnitaryCircuit_gate _ _).mpr ⟨hu,ih ht k⟩
    | query =>
      have ht := (isUnitaryCircuit_query C).mp hc
      cases k with
      | zero => simp [beforeQuery]
      | succ k => exact (isUnitaryCircuit_query _).mpr (ih ht k)

/-- The truncation executes at most k queries and never more than the original word. -/
theorem before_query_budget {I : Type} (C : Circuit I) (k : ℕ) :
    QueryCount (beforeQuery C k) = min k (QueryCount C) := by
  induction C generalizing k with
  | nil => simp [beforeQuery,QueryCount]
  | cons op C ih =>
    cases op with
    | gate U => simpa only [beforeQuery, QueryCount] using ih k
    | query => cases k <;> simp [beforeQuery,QueryCount,ih]

variable {n : ℕ} {W S : Type} [Fintype W] [DecidableEq W]
local notation "H" => PolynomialWorkspace (Fin n) W

/-- The gate-word truncations reproduce the actual pre-query state list, tested against any
real readout. Summing over the random round therefore gives its cumulative physical weight. -/
theorem sum_before_query (C : Circuit H) (ψ : QState H) (x : Cube n) (f : QState H → ℝ) :
    (∑ k : Fin (QueryCount C), f (Run (workspaceBitOracle x) (beforeQuery C k.val) ψ)) =
      ((oracleQueryInputs x C ψ).map f).sum := by
  induction C generalizing ψ with
  | nil => simp [oracleQueryInputs]
  | cons op C ih =>
    cases op with
    | gate U =>
      simpa only [QueryCount, beforeQuery, Run, oracleQueryInputs] using ih (ApplyGate U ψ)
    | query =>
      simp only [QueryCount, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, beforeQuery,
        Run, oracleQueryInputs, List.map_cons, List.sum_cons, ih]

/-- The conditional measurement distribution is obtained by summing Born weights over all
workspace basis states with the given address, with neither answer nor work bits observed. -/
noncomputable def roundAddressLaw (C : Circuit H) (ψ : QState H) (hc : IsUnitaryCircuit C)
    (hψ : Normalized ψ) (x : Cube n) (k : ℕ) : FinDist (Fin n) where
  prob i := MeasureProb (Run (workspaceBitOracle x) (beforeQuery C k) ψ) (workspaceMarkFiber {i})
  nonneg i := measureProb_nonneg _ _
  sum_one := by
    have he (i : Fin n) : workspaceMarkFiber (W := W) {i} = workspaceQueryFiber (W := W) i := by
      ext a; simp [workspaceMarkFiber,workspaceQueryFiber]
    simp_rw [he]
    exact measureProb_sum_workspaceQueryFiber
      ((before_query_unitary C hc k).normalized_run (workspaceBitOracle_unitary _) hψ)

/-- Marginalize a finite conditional distribution over a uniformly sampled parameter. -/
noncomputable def uniformMixture {A I : Type} [Fintype A] [Nonempty A] [Fintype I] (p : A → FinDist I) : FinDist I where
  prob i := seedMean (fun a => (p a).prob i)
  nonneg i := div_nonneg (Finset.sum_nonneg (fun a _ => (p a).nonneg i)) (Nat.cast_nonneg _)
  sum_one := by
    unfold seedMean
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [FinDist.sum_one]

/-- Randomize the completion seed and the query index, then read the address by its quantum
measurement law at that actual query. The output is a single address. -/
noncomputable def sampleAddress [Fintype S] [Nonempty S] (C : Circuit H) (ψ : QState H) (hc : IsUnitaryCircuit C)
    (hψ : Normalized ψ) (hT : 0 < QueryCount C) (t : List (Fin n × Bool)) (G : S → Cube n) :
    FinDist (Fin n) := by
  letI : Nonempty (Fin (QueryCount C)) := ⟨⟨0,hT⟩⟩
  exact uniformMixture (fun s : S => uniformMixture (fun k : Fin (QueryCount C) =>
    roundAddressLaw C ψ hc hψ (complete t (G s)) k.val))

/-- The scaled address probability equals the seeded average of the original visitation weight. -/
theorem sample_address_weight [Fintype S] [Nonempty S] (C : Circuit H) (ψ : QState H)
    (hc : IsUnitaryCircuit C) (hψ : Normalized ψ) (hT : 0 < QueryCount C)
    (t : List (Fin n × Bool)) (G : S → Cube n) (i : Fin n) :
    (QueryCount C:ℝ)*(sampleAddress C ψ hc hψ hT t G).prob i =
      seedMean (fun s => addressWeight C ψ i (complete t (G s))) := by
  have nz : (QueryCount C:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have one (x : Cube n) :
      (QueryCount C:ℝ)*seedMean (fun k : Fin (QueryCount C) => (roundAddressLaw C ψ hc hψ x k.val).prob i) =
        addressWeight C ψ i x := by
    unfold seedMean
    rw [Fintype.card_fin, ←mul_div_assoc, mul_div_cancel_left₀ _ nz]
    exact sum_before_query C ψ x (fun φ => MeasureProb φ (workspaceMarkFiber {i}))
  change (QueryCount C:ℝ) * ((∑ s, seedMean (fun k : Fin (QueryCount C) =>
    (roundAddressLaw C ψ hc hψ (complete t (G s)) k.val).prob i)) / (Fintype.card S:ℝ)) = _
  rw [←mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℝ => z / (Fintype.card S:ℝ))
  exact Finset.sum_congr rfl (fun s _ => one (complete t (G s)))

/-- Fair marginals for the full circuit suffice for every truncated pre-query measurement.
The seeded expected visitation weight therefore equals the full uniform-completion weight. -/
theorem address_completion_weight [Fintype S] (C : Circuit H) (ψ : QState H)
    (t : List (Fin n × Bool)) (G : S → Cube n) (hG : HasFairMarginals (2*QueryCount C) G) (i : Fin n) :
    seedMean (fun s => addressWeight C ψ i (complete t (G s))) =
      cubeExpect n (muWeight (1/2) n) (fun x => addressWeight C ψ i (complete t x)) := by
  let A := workspaceMarkFiber (W := W) {i}
  let response (k : Fin (QueryCount C)) (x : Cube n) :=
    wordAcceptance (beforeQuery C k.val) ψ A (complete t x)
  have exactMean (k : Fin (QueryCount C)) :
      seedMean (fun s => response k (G s)) = cubeExpect n (muWeight (1/2) n) (response k) := by
    apply circuit_completion_mean
    intro J hJ
    apply hG
    rw [before_query_budget] at hJ
    omega
  have repr (x : Cube n) : addressWeight C ψ i (complete t x) = ∑ k, response k x :=
    (sum_before_query C ψ (complete t x) (fun φ => MeasureProb φ A)).symm
  simp only [repr, seedMean, cubeExpect, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_comm (f := fun x k => muWeight (1/2) n x * response k x)]
  exact Finset.sum_congr rfl (fun k _ => exactMean k)

/-- Unnormalized expected visitation of one address after a finite restriction, averaged over
a fully random completion of the other bits. -/
noncomputable def completionWeight (C : Circuit H) (ψ : QState H) (t : List (Fin n × Bool)) (i : Fin n) : ℝ :=
  cubeExpect n (muWeight (1/2) n) (fun x => addressWeight C ψ i (complete t x))

/-- Binary prefix interpreted in the usual most-significant-bit-first convention. -/
def prefixIndex (p : List Bool) : ℕ := p.foldl (fun a b => 2*a + if b then 1 else 0) 0

/-- The contiguous interval of addresses specified by the prefix and remaining bit count. -/
def addressInterval (n h : ℕ) (p : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => prefixIndex p * 2^h ≤ i.val ∧ i.val < (prefixIndex p+1)*2^h

/-- Indicators of adjacent half-open integer intervals partition the parent indicator. -/
private theorem split_interval (l mid r j : ℕ) (v : ℝ) (hl : l ≤ mid) (hr : mid ≤ r) :
    (if l ≤ j ∧ j < mid then v else 0) + (if mid ≤ j ∧ j < r then v else 0) =
      (if l ≤ j ∧ j < r then v else 0) := by
  split_ifs <;> (try simp only [zero_add, add_zero]) <;> omega

/-- Summing the original finite coordinate weights over a dyadic interval agrees with the
recursive binary mass used by the heavy-address search, with absent addresses contributing zero. -/
theorem binary_interval_mass (v : Fin n → ℝ) (h : ℕ) (p : List Bool) :
    HeavySearch.mass (fun q => ∑ i ∈ addressInterval n 0 q, v i) h p =
      ∑ i ∈ addressInterval n h p, v i := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    rw [HeavySearch.mass, ih, ih]
    simp only [addressInterval, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have l : prefixIndex (p++[false])=2*prefixIndex p := by simp [prefixIndex,List.foldl_append]
    have r : prefixIndex (p++[true])=2*prefixIndex p+1 := by simp [prefixIndex,List.foldl_append]
    have a : prefixIndex p * 2^(h+1) = (2*prefixIndex p)*2^h := by rw [pow_succ]; ring
    have b : (prefixIndex p+1)*2^(h+1)=(2*prefixIndex p+1+1)*2^h := by rw [pow_succ]; ring
    rw [l,r,a,b]
    exact split_interval _ _ _ i.val (v i)
      (Nat.mul_le_mul_right (2^h) (Nat.le_succ (2*prefixIndex p)))
      (Nat.mul_le_mul_right (2^h) (Nat.le_succ (2*prefixIndex p+1)))

/-- The shot returns T on a prefix hit and zero otherwise. Its arithmetic average can be
computed exactly as a rational number from the observed hit count. -/
noncomputable def prefixReadout (T : ℕ) (A : Finset (Fin n)) (i : Fin n) : ℝ := if i∈A then T else 0

/-- On L independent quantum samples the rational estimate is T times the observed hit fraction. -/
def rationalPrefixEstimate {L : ℕ} (T : ℕ) (A : Finset (Fin n)) (samples : Fin L → Fin n) : ℚ :=
  (T:ℚ) * (Finset.univ.filter (fun k => samples k ∈ A)).card / L

/-- The cast of the actual rational output equals the sample average of physical readouts. -/
theorem rational_prefix_cast {L : ℕ} (T : ℕ) (A : Finset (Fin n)) (samples : Fin L → Fin n) :
    (rationalPrefixEstimate T A samples:ℝ) = FinDist.avg (prefixReadout T A) samples := by
  unfold rationalPrefixEstimate FinDist.avg prefixReadout
  push_cast
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The variance of a zero-or-T readout is at most T²/4. -/
private theorem hit_variance (law : FinDist (Fin n)) (T : ℕ) (A : Finset (Fin n)) :
    law.variance (prefixReadout T A) ≤ (T:ℝ)^2/4 := by
  let f := prefixReadout T A
  have e : (fun i => (f i)^2) = (fun i => (T:ℝ)*f i) := by
    funext i; dsimp only [f,prefixReadout]; split <;> ring
  have hm : law.expect (fun i => (T:ℝ)*f i) = (T:ℝ)*law.expect f := by
    unfold FinDist.expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  change law.variance f ≤ _
  rw [law.variance_eq_expect_sq_sub, e, hm]
  nlinarith [sq_nonneg (law.expect f-(T:ℝ)/2)]

/-- Exact mean and a finite-sample Chebyshev bound for the actual rational prefix estimator.
In particular L ε² η ≥ T²/4 suffices for failure probability at most η. -/
theorem prefix_estimation [Fintype S] [Nonempty S] (C : Circuit H) (ψ : QState H)
    (hc : IsUnitaryCircuit C) (hψ : Normalized ψ) (hT : 0 < QueryCount C)
    (t : List (Fin n × Bool)) (G : S → Cube n) (hG : HasFairMarginals (2*QueryCount C) G)
    (h : ℕ) (p : List Bool) (L : ℕ) (hL : 0<L) (ε : ℝ) (hε : 0<ε) :
    let law := sampleAddress C ψ hc hψ hT t G
    let A := addressInterval n h p
    let target := HeavySearch.mass (fun q => ∑ i ∈ addressInterval n 0 q, completionWeight C ψ t i) h p
    let estimate := rationalPrefixEstimate (L := L) (QueryCount C) A
    (∑ ω : Fin L → Fin n, law.probOf ω*(estimate ω:ℝ)) = target ∧
    ∀ η : ℝ, (QueryCount C:ℝ)^2/4 ≤ η*((L:ℝ)*ε^2) →
      law.probEvent (fun ω : Fin L → Fin n => ε < |(estimate ω:ℝ)-target|) ≤ η := by
  let law := sampleAddress C ψ hc hψ hT t G
  let A := addressInterval n h p
  let f := prefixReadout (QueryCount C) A
  let target := HeavySearch.mass (fun q => ∑ i ∈ addressInterval n 0 q, completionWeight C ψ t i) h p
  have mean : law.expect f=target := by
    rw [show target = ∑ i ∈ A, completionWeight C ψ t i from binary_interval_mass _ h p]
    unfold FinDist.expect
    change (∑ i, law.prob i * (if i∈A then (QueryCount C:ℝ) else 0)) = _
    simp only [mul_ite,mul_zero,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    exact (sample_address_weight C ψ hc hψ hT t G i).trans (address_completion_weight C ψ t G hG i)
  have e (ω : Fin L → Fin n) :
      (rationalPrefixEstimate (QueryCount C) A ω:ℝ) = FinDist.avg f ω := rational_prefix_cast _ _ _
  dsimp only
  change (∑ ω : Fin L → Fin n, law.probOf ω*(rationalPrefixEstimate (QueryCount C) A ω:ℝ)) = target ∧ _
  constructor
  · simp only [e]
    exact (law.expect_avg f hL).trans mean
  · intro η budget
    change law.probEvent (fun ω : Fin L → Fin n => ε < |(rationalPrefixEstimate (QueryCount C) A ω:ℝ)-target|) ≤ η
    simp only [e, ←mean]
    exact (law.chebyshev_avg f hL ε hε).trans ((div_le_iff₀ (by positivity)).mpr
      ((hit_variance law _ _).trans budget))

end Qatlib.Papers.Influence26.OracleCompletion.PrefixEstimator
