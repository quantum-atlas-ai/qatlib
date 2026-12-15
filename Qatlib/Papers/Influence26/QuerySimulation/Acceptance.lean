/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.QuerySimulation.DecisionTree
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Capstone
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeDegenerateVariance

/-! # From bounded quantum query circuits to deterministic estimators of acceptance

The stronger proved influence inequality supplies the full degree-dependent gain.
The recursion constructs a real-valued classical decision tree, counts every
queried input bit and bounds its uniform probability of failure.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.UniformSimulation
open Qatlib.Papers.Influence26 (Cube card_cube uniformMean variance zeroOneInfluence)
open Qatlib.Papers.Influence26
open Qatlib.Papers.AADistrib26
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- The two normalizations of the uniform cube mean coincide. -/
private theorem author_mean (u : Cube n → ℝ) : InfluenceBound.Bridge.Ex u = uniformMean u := by
  simp [InfluenceBound.Bridge.Ex, uniformMean]

/-- The flip used to estimate acceptance agrees with the bit update in the influence theorem. -/
private theorem author_flip (x : Cube n) (i : Fin n) : InfluenceBound.Bridge.flipBit x i = Qatlib.Papers.Influence26.flip i x := by
  funext j
  by_cases e : j=i
  · subst j; simp [InfluenceBound.Bridge.flipBit, Qatlib.Papers.Influence26.flip]
  · simp [InfluenceBound.Bridge.flipBit, Qatlib.Papers.Influence26.flip, e]

/-- A bounded cube polynomial has total raw influence at most eight times the squared degree bound. -/
private theorem energy_le_degree_budget (d : ℕ) (f : Cube n → ℝ) (hd : CubeDegreeLE d f)
    (hb : ∀ x, f x ∈ Set.Icc 0 1) : energy f ≤ 8*(d:ℝ)^2 := by
  have hp (x : Cube n) : (∑ i : Fin n, (f x - f (Qatlib.Papers.Influence26.flip i x))^2) ≤ 4*(d:ℝ)^2 :=
    cube_point_flip_square_sum_le hb hd x
  have push : energy f = uniformMean (fun x => ∑ i : Fin n, (f x - f (Qatlib.Papers.Influence26.flip i x))^2) := by
    unfold energy uniformMean zeroOneInfluence
    simp only [uniformMean, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [push]
  calc
    _ ≤ uniformMean (fun _ : Cube n => 4 * (d : ℝ)^2) := avg_mono hp
    _ = 4 * (d : ℝ)^2 := avg_const _
    _ ≤ 8 * (d : ℝ)^2 := by linarith [sq_nonneg (d : ℝ)]

/-- The author's square-form theorem supplies a rational high-variance gain on the range of
thresholds needed when a constant 1/2 estimator is insufficient. -/
theorem coordinate_gain_eighth {d : ℕ} (hdpos : 0 < d) {v : ℝ} (hv : 0 < v)
    (hsmall : v ≤ 1/8) (g : Cube n → ℝ) (hg : CubeDegreeLE d g)
    (hb : ∀ x, g x ∈ Set.Icc 0 1) (hvar : v < variance g) :
    ∃ i, 8*v^7/(d:ℝ)^6 ≤ zeroOneInfluence g i := by
  obtain ⟨P, hP, hev⟩ := cube_degree_to_mv_polynomial hg
  have he : InfluenceBound.Bridge.ev01 P = g := funext hev
  have ha := InfluenceBound.Bridge.explicitBound_sq n d P hP
    (by simpa [he] using hb) v hv (by simpa [he, author_mean, variance] using hvar.le)
  obtain ⟨i,hi⟩ := ha
  refine ⟨i, ?_⟩
  have hprinted : 192*v^5 ≤ 3125*Real.pi^8*(d:ℝ)^12*(zeroOneInfluence g i)^2 := by
    simpa [he, author_mean, author_flip, zeroOneInfluence] using hi
  have aux : 3125*Real.pi^8*(8:ℝ)^2*v^9 ≤ 192 := by
    calc
      _ ≤ 3125*(4:ℝ)^8*8^2*(1/8:ℝ)^9 := by gcongr; exact Real.pi_lt_four.le
      _ ≤ _ := by norm_num
  have hs : (8*v^7)^2 ≤ ((d:ℝ)^6*zeroOneInfluence g i)^2 := by
    by_contra! hl
    have hp := mul_lt_mul_of_pos_left hl (show 0 < 3125*Real.pi^8 by positivity)
    have hscale := mul_le_mul_of_nonneg_right aux (show 0 ≤ v^5 by positivity)
    nlinarith only [hscale,hp,hprinted]
  have hI : 0 ≤ zeroOneInfluence g i := by unfold zeroOneInfluence uniformMean; positivity
  have hlin := (sq_le_sq₀ (show 0 ≤ 8*v^7 by positivity)
                          (show 0 ≤ (d:ℝ)^6*zeroOneInfluence g i by positivity)).mp hs
  apply (div_le_iff₀ (show 0 < (d:ℝ)^6 by positivity)).2
  linarith only [hlin]

/-- For a [0,1]-valued degree-d cube function and positive tolerances, some deterministic
tree of depth at most (2d)^8/(ε^14 δ^8) estimates the function within ε except on uniform
mass at most δ. The depth bound is a real inequality on the integer worst-path count. -/
theorem bounded_cube_estimation (d : ℕ) (eps delta : ℝ) (he : 0 < eps) (hδ : 0 < delta)
    (f : Cube n → ℝ) (hd : CubeDegreeLE d f) (hb : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ tree : ResponseTree n Bool,
      (tree.depth:ℝ) ≤ (2*(d:ℝ))^8/(eps^14*delta^8) ∧ risk eps f tree ≤ delta := by
  have hbudget : (0:ℝ) ≤ (2*(d:ℝ))^8/(eps^14*delta^8) := by positivity
  by_cases big : 1 ≤ delta
  · exact ⟨.leaf 0, by simpa [ResponseTree.depth] using hbudget, (risk_le_one eps f _).trans big⟩
  by_cases half : 1/2 ≤ eps
  · have hzero (x : Cube n) : loss eps f (.leaf (1/2)) x = 0 := by
      have h := hb x
      have hr : |1/2-f x| ≤ eps := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
      change (if eps < |1/2 - f x| then (1 : ℝ) else 0) = 0
      exact ite_eq_right (not_lt.mpr hr)
    exact ⟨.leaf (1/2), by simpa [ResponseTree.depth] using hbudget,
      by rw [risk, show loss eps f (.leaf (1 / 2)) = fun _ => 0 from funext hzero, avg_const]; exact hδ.le⟩
  by_cases zero : d = 0
  · subst d
    obtain ⟨c,hc⟩ := cube_degree_zero_constant hd
    have hzero (x : Cube n) : loss eps f (.leaf c) x = 0 := by
      simp [loss, ResponseTree.eval, hc, not_lt.mpr he.le]
    exact ⟨.leaf c, by simp [ResponseTree.depth], by simpa [risk, uniformMean, hzero] using hδ.le⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero zero
  let v := eps^2*delta/2
  have hv : 0 < v := by dsimp [v]; positivity
  have hv8 : v ≤ 1/8 := by
    have h2 := pow_le_pow_left₀ he.le (le_of_not_ge half) 2
    have hm := mul_le_mul_of_nonneg_left (le_of_not_ge big) (sq_nonneg eps)
    dsimp [v]
    nlinarith only [h2,hm]
  let a := 8*v^7/(d:ℝ)^6
  have ha : 0 < a := by dsimp [a]; positivity
  let B := (2*(d:ℝ))^8/(eps^14*delta^8)
  let k := Nat.floor B
  obtain ⟨t,ht,_,hr⟩ := exists_tree_of_coordinate_gain d eps v a he hv.le ha
    (coordinate_gain_eighth hdpos hv hv8) k f hd hb
  refine ⟨t, ?_, ?_⟩
  · exact (show (t.depth:ℝ) ≤ k by exact_mod_cast ht).trans (Nat.floor_le hbudget)
  · have energyBound := energy_le_degree_budget d f hd hb
    have exactB : B*(a*delta) = 16*(d:ℝ)^2 := by
      dsimp [B,a,v]
      field_simp
      ring
    have above : B < (k:ℝ)+1 := Nat.lt_floor_add_one B
    have hmul := mul_lt_mul_of_pos_right above (mul_pos ha hδ)
    have hvdiv : v/eps^2 = delta/2 := by dsimp [v]; field_simp
    rw [hvdiv] at hr
    by_contra! bad
    have high := mul_lt_mul_of_pos_left bad
      (show 0 < a*((k:ℝ)+1) by positivity)
    nlinarith only [hr, hmul, exactB, energyBound, high]

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.ProbabilityCore.Concentration

/-- Acceptance of the actual finite bit-oracle circuit, with normalized input and unitary gates,
has a deterministic classical estimator with the paper's worst-case query cap. -/
theorem circuit_acceptance_estimation (W : Type) [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin n) W)) (ψ : QState (PolynomialWorkspace (Fin n) W))
    (E : Finset (PolynomialWorkspace (Fin n) W))
    (hC : ∀ U, Step.gate U ∈ C → U ∈ Matrix.unitaryGroup (PolynomialWorkspace (Fin n) W) ℂ)
    (hψ : Normalized ψ) {eps delta : ℝ} (he : 0 < eps) (hδ : 0 < delta) :
    ∃ tree : ResponseTree n Bool, (tree.depth:ℝ) ≤
      (4*(QueryCount C:ℝ))^8/(eps^14*delta^8) ∧
      risk eps (fun x => MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ) E)
        tree ≤ delta := by
  obtain ⟨t,ht,hr⟩ := bounded_cube_estimation (2*QueryCount C) eps delta he hδ _
    (circuit_cube_degree n W C ψ E) (circuit_accept_range n W C ψ E hC hψ)
  refine ⟨t, ?_, hr⟩
  convert ht using 1; push_cast; ring

end
end Qatlib.Papers.Influence26.UniformSimulation
