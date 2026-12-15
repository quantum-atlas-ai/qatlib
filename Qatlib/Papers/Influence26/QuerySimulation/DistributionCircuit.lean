/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.InfluenceBound.DistributionTransfer
public import Qatlib.Papers.Influence26.QuerySimulation.ProductSimulation
public import Qatlib.Papers.Influence26.QuerySimulation.SliceTree
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.CubeQueryInterfaces

/-! # Distributional classical simulation of bit-query quantum circuits

For each fixed interior bias, a single bivariate real polynomial bounds the number of
bit queries of deterministic estimators for both the Bernoulli product law and the
uniform slice of weight ⌊pn⌋. Their worst-case depth is bounded on all inputs, while
their absolute prediction error is averaged under the chosen law.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.DistributionSimulation

open Qatlib.Papers.AADistrib26
open Qatlib.Papers.Influence26.BiasedSimulation
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Matrix
noncomputable section

/-- A polynomial envelope for both product-law query depth and the size of the small
cube read in full by the slice estimator. Its variables are query budget and inverse error. -/
def distributionQueryBudget (K : ℝ) (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  4096 * (1 + MvPolynomial.C K * (2 * MvPolynomial.X 0 * MvPolynomial.X 1)^k
    + 2 * MvPolynomial.X 0 + MvPolynomial.X 1)^8

/-- A finite bit-query circuit has bounded, deterministic classical estimators under both a
fixed Bernoulli bias and its matched slice; one bivariate polynomial uniformly bounds all
their depths. The circuit input state is normalized and all interleaved gates are unitary. -/
theorem distributional_circuit_simulation (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
    ∀ (n T : ℕ), 0 < T → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (C : Circuit (PolynomialWorkspace (Fin n) W))
      (ψ : QState (PolynomialWorkspace (Fin n) W))
      (E : Finset (PolynomialWorkspace (Fin n) W)),
      QueryCount C ≤ T →
      (∀ U, Step.gate U ∈ C → U ∈ Matrix.unitaryGroup (PolynomialWorkspace (Fin n) W) ℂ) →
      Normalized ψ →
      let Q := fun x => MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ) E
      ∀ w : (Fin n → Bool) → ℝ, w = muWeight p n ∨ w = nuWeight p n →
      ∃ t : ResponseTree n Bool, (∀ x, t.eval x ∈ Set.Icc 0 1) ∧
        (t.depth:ℝ) ≤ MvPolynomial.eval ![(T:ℝ), ε⁻¹] P ∧
        cubeExpect n w (fun x => |t.eval x-Q x|) ≤ ε := by
  classical
  have aa := (InfluenceBound.biased_product_and_slice_polynomial_influence p hp0 hp1).1
  obtain ⟨K,k,hK,hsim⟩ := product_polynomial_simulation p hp0 hp1 aa
  refine ⟨distributionQueryBudget K k, ?_⟩
  intro n T hT ε he he1 W _ _ C ψ E hCT hC hψ
  let Q := fun x => MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ) E
  have hb : ∀ x, Q x ∈ Set.Icc 0 1 := circuit_accept_range n W C ψ E hC hψ
  have hd : CubeDegreeLE (2*T) Q := by
    obtain ⟨c,hc,hf⟩ := circuit_cube_degree n W C ψ E
    exact ⟨c, fun S hs => hc S (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hCT) hs), hf⟩
  obtain ⟨t,ht,htu,hs⟩ := hsim n (2*T) (by omega) ε he he1 Q hd hb
  change cubeExpect n (muWeight p n) (fun x => (t.eval x-Q x)^2) ≤ ε^2/2 at hs
  let A := K * (2*(T:ℝ)*ε⁻¹)^k
  let R := 1+A+2*(T:ℝ)+ε⁻¹
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  have E0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr he.le
  have T0 : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have Adepth : (t.depth:ℝ) ≤ A := by
    simpa [A, div_eq_mul_inv] using ht
  have r1 : 1 ≤ R := by dsimp [R]; linarith only [A0,E0,T0]
  have rpos := zero_le_one.trans r1
  have rd : (t.depth:ℝ) ≤ R := by dsimp [R]; linarith only [Adepth,T0,E0]
  have re : ε⁻¹ ≤ R := by dsimp [R]; linarith only [A0,T0]
  have rm : ((max t.depth (2*T):ℕ):ℝ) ≤ R := by
    rw [Nat.cast_max]
    refine max_le rd ?_
    push_cast
    dsimp [R]
    linarith only [A0,E0]
  have hpow : R ≤ R^8 := le_self_pow₀ r1 (by decide)
  have leading : (t.depth:ℝ) ≤ 4096*R^8 :=
    rd.trans (hpow.trans (by nlinarith only [pow_nonneg rpos 8]))
  have dominate : (16*((2*max t.depth (2*T) : ℕ):ℝ)^2/ε^2)^2 ≤ 4096*R^8 := by
    calc
      _ = 4096*((max t.depth (2*T):ℕ):ℝ)^4*(ε⁻¹)^4 := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, ← inv_pow]
        ring
      _ ≤ 4096*R^4*R^4 := by gcongr
      _ = _ := by ring
  have evalBudget : MvPolynomial.eval ![(T:ℝ), ε⁻¹] (distributionQueryBudget K k) =
      4096*R^8 := by simp [distributionQueryBudget,R,A]
  intro _acceptance w hw
  rcases hw with rfl | rfl
  · refine ⟨t,htu,leading.trans_eq evalBudget.symm,?_⟩
    have weight := muWeight_cubeWeight hp0.le hp1.le n
    have v := cubeVar_nonneg n weight (fun x => |t.eval x-Q x|)
    rw [cube_var_eq_second_moment_sub_sq _ weight] at v
    simp only [sq_abs] at v
    have hmass : 0 ≤ cubeExpect n (muWeight p n) (fun x => |t.eval x-Q x|) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (weight.1 x) (abs_nonneg _)
    apply (sq_le_sq₀ hmass he.le).mp
    linarith only [v, hs, sq_nonneg ε]
  · obtain ⟨u,hu,depth,err⟩ := exists_slice_tree_of_product_square_estimator p hp0 hp1
      Q hd hb t htu ε he hs
    exact ⟨u,hu,depth.trans ((max_le leading dominate).trans_eq evalBudget.symm),err⟩

end
end Qatlib.Papers.Influence26.DistributionSimulation
