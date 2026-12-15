/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.QuerySimulation.Acceptance
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdversarySearch.WorkspaceMarkSetHybrid

/-! # An influential variable receives query weight

For the standard Boolean bit oracle, the visitation weight Wᵢ(x) is the sum of
the pre-query Born probabilities of addressing coordinate i on input x. The
hybrid inequality compares the change on flipping i with this weight. Together
with the proved influence theorem this gives [BlancDocterStrassleTan2026], Claim A.1, for ordinary
sequential word queries (each oracle instruction is a round). -/
@[expose] public section
namespace Qatlib.Papers.Influence26.QueryWeights
open Qatlib.Papers.Influence26 (Cube card_cube uniformMean variance zeroOneInfluence)
open Qatlib.Papers.Influence26
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The event probability of a Boolean bit-oracle quantum query word. -/
def wordAcceptance (C : Circuit (PolynomialWorkspace (Fin n) W))
    (ψ : QState (PolynomialWorkspace (Fin n) W)) (E : Finset (PolynomialWorkspace (Fin n) W))
    (x : Cube n) : ℝ := MeasureProb (Run (workspaceBitOracle x) C ψ) E

/-- The total pre-query Born mass at one specified address on the actual input. -/
def addressWeight (C : Circuit (PolynomialWorkspace (Fin n) W))
    (ψ : QState (PolynomialWorkspace (Fin n) W)) (i : Fin n) (x : Cube n) : ℝ :=
  ((oracleQueryInputs x C ψ).map
    (fun φ => MeasureProb φ (workspaceMarkFiber (W := W) {i}))).sum

/-- The physical visitation weights partition the actual number of oracle queries, for each input. -/
theorem sum_addressWeight (C : Circuit (PolynomialWorkspace (Fin n) W))
    (ψ : QState (PolynomialWorkspace (Fin n) W)) (hC : IsUnitaryCircuit C)
    (hψ : Normalized ψ) (x : Cube n) : ∑ i, addressWeight C ψ i x = (QueryCount C : ℝ) := by
  let states := oracleQueryInputs x C ψ
  obtain ⟨hlen,hm⟩ := oracle_query_inputs_accounting x C ψ hC hψ
  have fiber (i : Fin n) : workspaceMarkFiber (W := W) {i} = workspaceQueryFiber (W := W) i := by
    ext a
    simp [workspaceMarkFiber,workspaceQueryFiber]
  have sum_states (i : Fin n) : addressWeight C ψ i x =
      ∑ k : Fin states.length, MeasureProb (states.get k) (workspaceQueryFiber (W := W) i) := by
    unfold addressWeight
    rw [fiber]
    change (states.map (fun φ => MeasureProb φ (workspaceQueryFiber (W := W) i))).sum = _
    conv_lhs => rw [← List.ofFn_get states, List.map_ofFn, List.sum_ofFn]
    rfl
  calc
    _ = ∑ i : Fin n, ∑ k : Fin states.length,
        MeasureProb (states.get k) (workspaceQueryFiber (W := W) i) :=
      Finset.sum_congr rfl (fun i _ => sum_states i)
    _ = ∑ k : Fin states.length, ∑ i : Fin n,
        MeasureProb (states.get k) (workspaceQueryFiber (W := W) i) := by rw [Finset.sum_comm]
    _ = ∑ _k : Fin states.length, (1:ℝ) := Finset.sum_congr rfl (fun k _ =>
      (hm _ (List.get_mem states k)).2)
    _ = (states.length:ℝ) := by simp
    _ = _ := by exact_mod_cast hlen

/-- A subevent of a cube has its usual relative counting measure. -/
def cubeMass (P : Cube n → Prop) : ℝ := uniformMean (fun x => if P x then 1 else 0)

/-- A normalized acceptance probability converts a square-root measurement gap to a squared
probability gap with factor four. -/
private theorem square_gap (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    (u-v)^2 ≤ 4*(Real.sqrt u-Real.sqrt v)^2 := by
  have su : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu.2
  have sv : Real.sqrt v ≤ 1 := by simpa using Real.sqrt_le_sqrt hv.2
  have hsum : (Real.sqrt u+Real.sqrt v)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))
       (show Real.sqrt u+Real.sqrt v ≤ 2 by linarith) 2
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using h
  have heq : u-v = (Real.sqrt u + Real.sqrt v)*(Real.sqrt u-Real.sqrt v) := by
    nlinarith only [Real.sq_sqrt hu.1,Real.sq_sqrt hv.1]
  calc
    (u-v)^2 = (Real.sqrt u+Real.sqrt v)^2 * (Real.sqrt u-Real.sqrt v)^2 := by
      rw [← mul_pow, ← heq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-- The pointwise sequential specialization of the hybrid inequality in [BlancDocterStrassleTan2026],
Proposition A.2, including its factor sixteen. -/
theorem flip_acceptance_le_weight (C : Circuit (PolynomialWorkspace (Fin n) W))
    (ψ : QState (PolynomialWorkspace (Fin n) W)) (E : Finset (PolynomialWorkspace (Fin n) W))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ) (i : Fin n) (x : Cube n) :
    (wordAcceptance C ψ E x - wordAcceptance C ψ E (Qatlib.Papers.Influence26.flip i x))^2 ≤
      16*(QueryCount C:ℝ)*addressWeight C ψ i x := by
  let z := Qatlib.Papers.Influence26.flip i x
  have hset : (Finset.univ.filter (fun j => x j ≠ z j)) = {i} := by
    ext j
    by_cases h : j=i
    · subst j; cases hj : x i <;> simp [z,Qatlib.Papers.Influence26.flip]
    · simp [z,Qatlib.Papers.Influence26.flip,h]
  have hyb := workspace_mark_set_hybrid_energy x z C ψ hC hψ
  rw [hset] at hyb
  let φ := Run (workspaceBitOracle (W := W) x) C ψ
  let χ := Run (workspaceBitOracle (W := W) z) C ψ
  have prob (y : Cube n) : wordAcceptance C ψ E y ∈ Set.Icc 0 1 :=
    circuit_accept_range n W C ψ E hC hψ y
  have born := measureProb_sqrt_lipschitz φ χ E
  have squared := pow_le_pow_left₀ (abs_nonneg _) born 2
  rw [sq_abs] at squared
  change ‖toEuclidean_fromVec (χ-φ)‖^2 ≤ 4*(QueryCount C:ℝ)*addressWeight C ψ i x at hyb
  have hmeas := square_gap (wordAcceptance C ψ E z) (wordAcceptance C ψ E x) (prob z) (prob x)
  change (Real.sqrt (wordAcceptance C ψ E z) - Real.sqrt (wordAcceptance C ψ E x))^2 ≤
     ‖toEuclidean_fromVec (χ-φ)‖^2 at squared
  change (wordAcceptance C ψ E x - wordAcceptance C ψ E z)^2 ≤ _
  nlinarith only [hmeas,squared,hyb]

/-- Averaging the actual-input hybrid bound compares the raw flip influence and expected query
weight for each coordinate. -/
theorem influence_le_expected_query_weight (C : Circuit (PolynomialWorkspace (Fin n) W))
    (ψ : QState (PolynomialWorkspace (Fin n) W)) (E : Finset (PolynomialWorkspace (Fin n) W))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ) (i : Fin n) :
    zeroOneInfluence (wordAcceptance C ψ E) i ≤
       16*(QueryCount C:ℝ)*uniformMean (addressWeight C ψ i) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => flip_acceptance_le_weight C ψ E hC hψ i x)
  rw [← Finset.mul_sum] at hs
  have h := div_le_div_of_nonneg_right hs (show 0 ≤ (Fintype.card (Cube n):ℝ) by positivity)
  simpa only [zeroOneInfluence,uniformMean,mul_div_assoc] using h

/-- Two sets of inputs with acceptance respectively above 2/3 and below 1/3 give
a lower bound on the variance, including the intervening unspecified inputs. -/
theorem acceptance_variance_of_two_tails (f : Cube n → ℝ) {δ : ℝ}
    (hlo : δ ≤ cubeMass (fun x => f x ≤ 1/3)) (hhi : δ ≤ cubeMass (fun x => 2/3 ≤ f x)) :
    δ/36 ≤ variance f := by
  let μ := uniformMean f
  have tail (P : Cube n → Prop)
      (hP : δ ≤ cubeMass P) (hgap : ∀ x, P x → (1:ℝ)/36 ≤ (f x-μ)^2) :
      δ/36 ≤ variance f := by
    have h (x : Cube n) : ((if P x then (1:ℝ) else 0)/36) ≤ (f x-μ)^2 := by
      by_cases hx : P x
      · simpa [hx] using hgap x hx
      · simp [hx,sq_nonneg]
    have hm := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x))
       (show 0 ≤ (Fintype.card (Cube n):ℝ) by positivity)
    have htail : cubeMass P/36 ≤ variance f := by
      simpa only [cubeMass,variance,uniformMean,← Finset.sum_div,div_div, mul_comm,μ] using hm
    linarith only [hP,htail]
  by_cases hμ : μ ≤ 1/2
  · apply tail _ hhi
    intro x hx
    have h : (1:ℝ)/6 ≤ f x-μ := by linarith
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) h 2]
  · apply tail _ hlo
    intro x hx
    have h : (1:ℝ)/6 ≤ μ-f x := by linarith
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) h 2]

/-- For a sequential T-query circuit whose accepting and rejecting thirds each have uniform
mass at least positive δ, one input coordinate has inverse-polynomial expected query weight.
The statement uses the pre-query states of the circuit, not an arbitrary assigned weight. -/
theorem exists_heavy_address (C : Circuit (PolynomialWorkspace (Fin n) W))
    (ψ : QState (PolynomialWorkspace (Fin n) W)) (E : Finset (PolynomialWorkspace (Fin n) W))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ) {δ : ℝ} (hδ : 0 < δ)
    (hlo : δ ≤ cubeMass (fun x => wordAcceptance C ψ E x ≤ 1/3))
    (hhi : δ ≤ cubeMass (fun x => 2/3 ≤ wordAcceptance C ψ E x))
    (hT : 0 < QueryCount C) :
    ∃ i, (δ/(72*(QueryCount C:ℝ)))^7 / (16*(QueryCount C:ℝ)) ≤
        uniformMean (addressWeight C ψ i) := by
  let f := wordAcceptance C ψ E
  have hd : CubeDegreeLE (2*QueryCount C) f := circuit_cube_degree n W C ψ E
  obtain ⟨P,deg,heval⟩ := cube_degree_to_mv_polynomial hd
  have he : InfluenceBound.Bridge.ev01 P = f := funext heval
  have prob (x : Cube n) : f x ∈ Set.Icc 0 1 := circuit_accept_range n W C ψ E hC hψ x
  have hvar := acceptance_variance_of_two_tails f hlo hhi
  have av (g : Cube n → ℝ) : InfluenceBound.Bridge.Ex g = uniformMean g := by
    simp [InfluenceBound.Bridge.Ex,uniformMean]
  have flip' (x : Cube n) (i : Fin n) : InfluenceBound.Bridge.flipBit x i = Qatlib.Papers.Influence26.flip i x := by
    funext j
    by_cases e : j=i
    · subst j; simp [InfluenceBound.Bridge.flipBit,Qatlib.Papers.Influence26.flip]
    · simp [InfluenceBound.Bridge.flipBit,Qatlib.Papers.Influence26.flip,e]
  obtain ⟨i,hi⟩ := InfluenceBound.Bridge.printedConjecture n (2*QueryCount C) P deg
    (by
      intro x
      change 0 ≤ InfluenceBound.Bridge.ev01 P x ∧ InfluenceBound.Bridge.ev01 P x ≤ 1
      rw [he]
      exact prob x)
    (δ/36) (by positivity)
    (by
      change δ/36 ≤ InfluenceBound.Bridge.Ex (fun x =>
        (InfluenceBound.Bridge.ev01 P x - InfluenceBound.Bridge.Ex (InfluenceBound.Bridge.ev01 P))^2)
      simpa only [he,av,variance] using hvar)
  refine ⟨i, (div_le_iff₀ (by positivity)).2 ?_⟩
  have hi' : ((δ/36)/((2*QueryCount C:ℕ):ℝ))^7 ≤ zeroOneInfluence f i := by
    change ((δ/36)/((2*QueryCount C:ℕ):ℝ))^7 ≤ InfluenceBound.Bridge.Ex (fun x =>
      (InfluenceBound.Bridge.ev01 P x -
        InfluenceBound.Bridge.ev01 P (InfluenceBound.Bridge.flipBit x i))^2) at hi
    simpa only [he,av,flip',zeroOneInfluence] using hi
  have lower : (δ/(72*(QueryCount C:ℝ)))^7 ≤ zeroOneInfluence f i := by
    have hden : δ/(72*(QueryCount C:ℝ)) = (δ/36)/((2*QueryCount C:ℕ):ℝ) := by
      push_cast
      rw [div_div]
      congr 1
      ring
    rwa [hden]
  have upper := influence_le_expected_query_weight C ψ E hC hψ i
  change zeroOneInfluence f i ≤ _ at upper
  linarith only [lower,upper,mul_comm (uniformMean (addressWeight C ψ i)) (16*(QueryCount C:ℝ))]

end
end Qatlib.Papers.Influence26.QueryWeights
