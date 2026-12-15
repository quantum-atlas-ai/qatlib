/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TuraevViro10.MainResults.ReadoutSampling
public import Qatlib.Papers.TuraevViro10.MainResults.HadamardTestSupplement
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces

/-!
# Logarithmic confidence for Turaev–Viro readout

The two Hadamard tests used in [AlagicEtAl2010] yield a product law for the real and imaginary
readout bits. Independent repetitions give a logarithmic confidence budget and an explicit
error bound at the source's normalization scale.

## References

* [Alagic et al., 2010][AlagicEtAl2010]
-/

@[expose] public section
noncomputable section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Papers.TuraevViro10.MainResults.WrtBridge
open Qatlib.Papers.TuraevViro10.MainResults.WrtBridge.TuraevViroModel
open Qatlib.Papers.TuraevViro10.MainResults.ApproximationGuarantee
open Qatlib.Papers.TuraevViro10.MainResults.ReadoutSampling
open Qatlib.Papers.TuraevViro10.MainResults.HadamardTest
open scoped Classical BigOperators

namespace Qatlib.Papers.TuraevViro10.MainResults

private theorem avg_hoeffding {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω)
    (f : Ω → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) {K : ℕ} (hK : 0 < K)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun ω : Fin K → Ω => u < |FinDist.avg f ω - p.expect f|) ≤
      2 * Real.exp (-2 * u ^ 2 * (K : ℝ)) := by
  let w : Fin K → ℝ := fun _ => (K : ℝ)⁻¹
  let g : Fin K → Ω → ℝ := fun _ => f
  let a : Fin K → ℝ := fun _ => 0
  let b : Fin K → ℝ := fun _ => 1
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hS : (∑ i, (w i)^2 * (b i - a i)^2) = (K : ℝ)⁻¹ := by
    simp only [w, a, b, sub_zero, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hev : weightedSum w g = (FinDist.avg f : (Fin K → Ω) → ℝ) := by
    funext ω
    simp only [weightedSum, FinDist.avg, w, g, ← Finset.mul_sum, div_eq_mul_inv]
    exact mul_comm _ _
  have hexp : (independent (fun _ : Fin K => p)).expect (FinDist.avg f) = p.expect f :=
    p.expect_avg f hK
  have h := independent_weighted_hoeffding (fun _ : Fin K => p) w g a b u
    (fun _ => zero_le_one) (fun _ x => hf x) hu (by rw [hS]; exact inv_pos.mpr hKR)
  rw [hev, hexp, hS, div_inv_eq_mul] at h
  exact (probEvent_mono p (fun _ hx => hx.le)).trans h

/-- The number of independent real-imaginary readout pairs at bit tolerance `u`. -/
def logarithmicShots (u δ : ℝ) : ℕ := ⌈Real.log (4 / δ) / (2 * u ^ 2)⌉₊

/-- Both bit means meet the tolerance at the logarithmic shot budget. -/
theorem logarithmicReadout (p : FinDist (Bool × Bool)) (u δ : ℝ)
    (hu : 0 < u) (hδ : δ ∈ Set.Ioc 0 1) :
    let K := logarithmicShots u δ
    0 < K ∧ (K : ℝ) ≤ Real.log (4 / δ) / (2 * u ^ 2) + 1 ∧
    1 - δ ≤ p.probEvent (L := K)
      (fun ω => |FinDist.avg reBit ω - p.expect reBit| ≤ u ∧
        |FinDist.avg imBit ω - p.expect imBit| ≤ u) := by
  let K := logarithmicShots u δ
  let x := Real.log (4 / δ) / (2 * u ^ 2)
  have hdr : (0 : ℝ) < 4 / δ := div_pos (by norm_num) hδ.1
  have hx : 0 < x := by
    have h : 1 < (4 : ℝ) / δ := (lt_div_iff₀ hδ.1).mpr (by linarith [hδ.2])
    exact div_pos (Real.log_pos h) (by positivity)
  have hceil : x ≤ (K : ℝ) := Nat.le_ceil x
  have hK : 0 < K := by exact_mod_cast hx.trans_le hceil
  refine ⟨hK, (Nat.ceil_lt_add_one hx.le).le, ?_⟩
  have hre : ∀ z, reBit z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    rcases z with ⟨a,b⟩
    cases a <;> norm_num [reBit]
  have him : ∀ z, imBit z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    rcases z with ⟨a,b⟩
    cases b <;> norm_num [imBit]
  have hrate : Real.log (4 / δ) ≤ (K : ℝ) * (2 * u ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < 2 * u ^ 2)).mp hceil
  have hexp : Real.exp (-2 * u ^ 2 * (K : ℝ)) ≤ δ / 4 := by
    calc
      _ ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log hdr, inv_div]
  have hbad := (probEvent_or_le p
    (fun ω : Fin K → Bool × Bool => u < |FinDist.avg reBit ω - p.expect reBit|)
    (fun ω : Fin K → Bool × Bool => u < |FinDist.avg imBit ω - p.expect imBit|)).trans
    (add_le_add (avg_hoeffding p reBit hre hK u hu) (avg_hoeffding p imBit him hK u hu))
  have hc := probEvent_compl (L := K) p
    (fun ω => |FinDist.avg reBit ω - p.expect reBit| ≤ u ∧
      |FinDist.avg imBit ω - p.expect imBit| ≤ u)
  simp only [not_and_or, not_le] at hc
  linarith

/-- The joint law of an unphased and a phased Hadamard-test zero-branch readout,
with the two tests performed independently. -/
def hadamardPairLaw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (v : H) (hv : ‖v‖ = 1) : FinDist (Bool × Bool) :=
  let a := prob0 (hadamardPair (ctrl U (ancillaPlus v)))
  let b := prob0 (hadamardPair (ctrl (phaseGate U) (ancillaPlus v)))
  have ha := prob0_mem_Icc U (fun c x => U.map_smul c x) v hv (U.norm_map v)
  have hb := prob0_imag_mem_Icc U (fun c x => U.map_smul c x) v hv (U.norm_map v)
  { prob := fun z => (if z.1 then a else 1 - a) * (if z.2 then b else 1 - b)
    nonneg := fun ⟨s,t⟩ => by
      cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact mul_nonneg (by first | exact ha.1 | exact sub_nonneg.mpr ha.2)
          (by first | exact hb.1 | exact sub_nonneg.mpr hb.2)
    sum_one := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      ring }

/-- The physical readout law has the two source amplitude means. -/
theorem hadamardPairLaw_means {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (v : H) (hv : ‖v‖ = 1) :
    let p := hadamardPairLaw U v hv
    p.expect reBit = (1 + (inner ℂ v (U v)).re) / 2 ∧
      p.expect imBit = (1 + (inner ℂ v (U v)).im) / 2 := by
  dsimp only
  constructor
  · rw [← prob0_real U (fun c x => U.map_smul c x) v hv (U.norm_map v)]
    simp only [FinDist.expect, hadamardPairLaw, reBit, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [← prob0_imag U (fun c x => U.map_smul c x) v hv (U.norm_map v)]
    simp only [FinDist.expect, hadamardPairLaw, imBit, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    ring

/-- The two Hadamard readout heads give the normalized and scaled approximation guarantee
when the supplied walk operator realizes the invariant amplitude. -/
theorem tv_hadamard_logarithmic {P ι H : Type*} [Fintype P] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : TuraevViroModel P ι) {g : ℕ} (hg : 1 ≤ g) (x : ι)
    (U : H →ₗᵢ[ℂ] H) (v : H) (hv : ‖v‖ = 1) (hampl : inner ℂ v (U v) = M.amplitude g x)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : δ ∈ Set.Ioc 0 1) :
    let K := logarithmicShots (ε / 8) δ
    let p := hadamardPairLaw U v hv
    (K : ℝ) ≤ Real.log (4 / δ) / (2 * (ε / 8) ^ 2) + 1 ∧
    Fintype.card (Fin K × Bool) = 2 * K ∧
    1 - δ ≤ p.probEvent (L := K)
      (fun ω => |M.D ^ (2 * (g - 1)) *
          ((2 * FinDist.avg reBit ω - 1) ^ 2 + (2 * FinDist.avg imBit ω - 1) ^ 2) -
          M.tvInvariant g x| ≤ M.D ^ (2 * (g - 1)) * ε) := by
  let p := hadamardPairLaw U v hv
  obtain ⟨hK, hcost, hgood⟩ := logarithmicReadout p (ε / 8) δ (by positivity) hδ
  obtain ⟨hre, him⟩ := hadamardPairLaw_means U v hv
  rw [hampl] at hre him
  refine ⟨hcost, by simp [mul_comm], hgood.trans (probEvent_mono p ?_)⟩
  intro ω hω
  have hbit (f : Bool × Bool → ℝ) (h : ∀ z, f z ∈ Set.Icc 0 1) :
      |2 * FinDist.avg f ω - 1| ≤ 1 := by
    have hb := avg_mem_Icc hK f (fun z => (h z).1) (fun z => (h z).2) ω
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hf (f : Bool × Bool → ℝ) (a : ℝ) (hmean : p.expect f = (1 + a) / 2)
      (he : |FinDist.avg f ω - p.expect f| ≤ ε / 8) :
      |2 * FinDist.avg f ω - 1 - a| ≤ ε / 4 := by
    rw [hmean] at he
    rw [show 2 * FinDist.avg f ω - 1 - a = 2 * (FinDist.avg f ω - (1 + a) / 2) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hr := hf reBit _ hre hω.1
  have hi := hf imBit _ him hω.2
  apply tvEstimate_error_le M hg x
  rw [normalizedTvInvariant_eq_normSq M hg x]
  have he := modulusSq_error_le hr hi (M.amplitude_le_one g x)
    (hbit reBit (fun ⟨s,_⟩ => by cases s <;> norm_num [reBit]))
    (hbit imBit (fun ⟨_,t⟩ => by cases t <;> norm_num [imBit]))
  linarith

end Qatlib.Papers.TuraevViro10.MainResults
