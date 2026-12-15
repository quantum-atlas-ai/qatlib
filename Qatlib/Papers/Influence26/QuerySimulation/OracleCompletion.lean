/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.QueryWeights
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubePolynomial

/-!
# Restricted oracle circuits and averages over short seeds

[BlancDocterStrassleTan2026], Claim 10.4. The acceptance probability of a T-query circuit
is a polynomial of degree at most 2T. A generator whose outputs have uniform marginals
on every set of at most 2T coordinates gives the exact uniform completion mean, including
after fixing an arbitrary finite transcript.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion
open Qatlib.Papers.Influence26 (Cube)

open Finset
open Qatlib.Papers.Influence26
open Qatlib.Papers.Influence26.UniformSimulation
open Qatlib.Papers.Influence26.QueryWeights
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
noncomputable section
variable {n d : ℕ}

/-- Overwrite the fixed coordinates in an oracle completion. Earlier entries take precedence
if an arbitrary list repeats an address. A consistent transcript is independent of this choice. -/
def complete : List (Fin n × Bool) → Cube n → Cube n
  | [], x => x
  | (i,b)::rest, x => pin i b (complete rest x)

/-- Substituting any finite restriction into an oracle polynomial preserves the degree cap. -/
theorem degree_complete {f : Cube n → ℝ} (hd : CubeDegreeLE d f) (t : List (Fin n × Bool)) :
    CubeDegreeLE d (fun x => f (complete t x)) := by
  induction t generalizing f with
  | nil => exact hd
  | cons v rest ih =>
    obtain ⟨i,b⟩ := v
    exact ih (degree_pin hd i b)

/-- The finite seed expectation is the ordinary uniform counting average. -/
def seedMean {S : Type*} [Fintype S] (f : S → ℝ) : ℝ := (∑ s, f s)/(Fintype.card S : ℝ)

/-- All joint truth marginals through order d agree with independent fair oracle bits. -/
def HasFairMarginals {S : Type*} [Fintype S] (d : ℕ) (G : S → Cube n) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ d →
    seedMean (fun s => if ∀ i ∈ A, G s i=true then (1:ℝ) else 0) = (1/2:ℝ)^A.card

/-- A zero-one monomial is the indicator of all its bits being true. -/
private theorem monomial_indicator (A : Finset (Fin n)) (x : Cube n) :
    cubeMonomial A x = if ∀ i ∈ A, x i=true then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ A, x i=true
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi => by simp [h i hi]
  · push Not at h
    obtain ⟨i,hi,hx⟩ := h
    have hn : ¬∀ j ∈ A, x j=true := fun e => by simpa [hx] using e i hi
    rw [ite_eq_right hn]
    exact prod_eq_zero hi (by simp [hx])

/-- A degree-d cube function has the same mean under a finite generator with fair d-coordinate
marginals as under a full independent uniform oracle. -/
theorem mean_eq_of_fair_marginals {S : Type*} [Fintype S] (G : S → Cube n)
    (hG : HasFairMarginals d G) {f : Cube n → ℝ} (hd : CubeDegreeLE d f) :
    seedMean (fun s => f (G s)) = cubeExpect n (muWeight (1/2) n) f := by
  classical
  obtain ⟨c,hc,hf⟩ := hd
  have hrepr (x) : f x=∑ A, c A*cubeMonomial A x := hf x
  let half : Fin n → Polynomial ℝ := fun _ => Polynomial.C (1/2)
  have hev := cube_expectation_polynomial_eval c hrepr half 0
  have hdest : cubeExpect n (muWeight (1/2) n) f = ∑ A, c A*(1/2:ℝ)^A.card := by
    change cubeExpect n (cubeCoordinateWeight (fun _ : Fin n => (1/2 : ℝ))) f = _
    simpa [cubeExpectationPolynomial, half,
      Polynomial.eval_finsetSum, Polynomial.eval_prod] using hev.symm
  rw [hdest]
  unfold seedMean
  simp_rw [hrepr]
  rw [Finset.sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro A _
  by_cases ha : A.card ≤ d
  · have hmass : seedMean (fun s => cubeMonomial A (G s))=(1/2:ℝ)^A.card := by
      simpa only [monomial_indicator] using hG A ha
    rw [←mul_sum,mul_div_assoc]
    exact congrArg (fun r => c A*r) hmass
  · simp [hc A (lt_of_not_ge ha)]

/-- A finite seeded oracle computes exactly the same mean acceptance after any finite
restriction as a full independently uniform completion of the unknown bits. -/
theorem circuit_completion_mean {W S : Type} [Fintype W] [DecidableEq W] [Fintype S]
    (C : Circuit (PolynomialWorkspace (Fin n) W)) (ψ : QState (PolynomialWorkspace (Fin n) W))
    (E : Finset (PolynomialWorkspace (Fin n) W)) (t : List (Fin n × Bool)) (G : S → Cube n)
    (hG : HasFairMarginals (2*QueryCount C) G) :
    seedMean (fun s => wordAcceptance C ψ E (complete t (G s))) =
    cubeExpect n (muWeight (1/2) n) (fun x => wordAcceptance C ψ E (complete t x)) :=
  mean_eq_of_fair_marginals G hG (degree_complete (f:=wordAcceptance C ψ E)
    (circuit_cube_degree n W C ψ E) t)

end

/-- An executable exact average of a rational response over all k-bit seeds. It enumerates
`2^k` seed values, so this is a finite algorithm independently of a complexity-class collapse. -/
def rationalSeedAverage (k : ℕ) (q : Fin (2^k) → ℚ) : ℚ :=
  (∑ s, q s)/(2:ℚ)^k

/-- Casting the executable exact average to the reals recovers the uniform seed expectation. -/
theorem rationalSeedAverage_cast (k : ℕ) (q : Fin (2^k) → ℚ) :
    (rationalSeedAverage k q : ℝ) = seedMean (fun s => (q s:ℝ)) := by
  simp [rationalSeedAverage,seedMean]

/-- Enumerating rational predictions of the seeded oracle-circuit acceptance gives a certified
approximation to the full restricted-oracle mean. A per-seed error bound survives averaging
without a factor depending on the number of seeds. -/
theorem approximate_completion_average {n k : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin n) W)) (ψ : QState (PolynomialWorkspace (Fin n) W))
    (E : Finset (PolynomialWorkspace (Fin n) W)) (t : List (Fin n × Bool))
    (G : Fin (2^k) → Cube n) (hG : HasFairMarginals (2*QueryCount C) G)
    (q : Fin (2^k) → ℚ) (η : ℝ)
    (hq : ∀ s, |(q s:ℝ)-wordAcceptance C ψ E (complete t (G s))|≤η) :
    |(rationalSeedAverage k q : ℝ) -
      cubeExpect n (muWeight (1/2) n) (fun x => wordAcceptance C ψ E (complete t x))|≤η := by
  rw [←circuit_completion_mean C ψ E t G hG, rationalSeedAverage_cast]
  have hp : 0 < (Fintype.card (Fin (2^k)):ℝ) := by simp
  unfold seedMean
  rw [←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s, |(q s:ℝ)-wordAcceptance C ψ E (complete t (G s))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin (2^k), η := sum_le_sum fun s _ => hq s
    _ = _ := by simp [nsmul_eq_mul,mul_comm]
end Qatlib.Papers.Influence26.OracleCompletion
