/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Readout
public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Agreement
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# The upper bound preceding the conjecture in Section 7

The optimal energy bounds the Born mean on each finite sample.
We integrate and pass to the limit. The SK ensemble identity
from reference [13] and the limiting optimal value used in the
paper are inputs. No identification of different orders of
optimization and limits is made.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Ensemble

open Definitions Circuit Filter Topology MeasureTheory

variable {n p : ℕ} (β γ : Fin p → ℝ)

/-- Upper-triangle convention for a realization of Eq. (6.1). -/
def cost (J : Fin n → Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  (∑ i, ∑ j with i < j, J i j * spin (x i) * spin (x j)) / Real.sqrt n

/-- Expected energy per spin of the alternating circuit on one sample. -/
def output (c : (Fin n → Bool) → ℝ) :=
  ∑ x, probability β γ c x * (c x / n)

/-- Maximum classical energy per spin on the same sample. -/
def optimum (c : (Fin n → Bool) → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => c x / n)

/-- This comparison uses the actual Born distribution of the
finite circuit and holds pointwise for arbitrary couplings. -/
theorem pointwise (c : (Fin n → Bool) → ℝ) : output β γ c ≤ optimum c := by
  calc
    _ ≤ ∑ x, probability β γ c x * optimum c :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun x => c x / n) (Finset.mem_univ x))
        (probability_nonneg β γ c x)
    _ = _ := by rw [← Finset.sum_mul,probability_total,one_mul]

variable {Ω : Type} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (C : (n : ℕ) → Ω → (Fin n → Bool) → ℝ)

/-- Ensemble average of the per-spin circuit output at size n. -/
def average (n : ℕ) :=
  ∫ ω, output β γ (C n ω) ∂(μ n)

/-- Ensemble average of the classical optimum per spin at size n. -/
def best (n : ℕ) :=
  ∫ ω, optimum (C n ω) ∂(μ n)

/-- Comparison of the two integrals under the same law. -/
theorem average_le (hc : Integrable (fun ω => output β γ (C n ω)) (μ n))
    (hb : Integrable (fun ω => optimum (C n ω)) (μ n)) :
    average β γ μ C n ≤ best μ C n :=
  integral_mono hc hb (fun _ => pointwise β γ _)

/-- Transfer any integrable sequence of diagonal models with the SK
value as its ensemble limit and a finite limiting optimal energy P.
In Eq. (6.1) one uses C n ω = cost (J n ω). -/
theorem coefficient_bound {P : ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (fun ω => output β γ (C n ω)) (μ n) ∧
      Integrable (fun ω => optimum (C n ω)) (μ n))
    (hv : Tendsto (fun n => (average β γ μ C n : ℂ)) atTop (𝓝 (SK.value β γ)))
    (hb : Tendsto (best μ C) atTop (𝓝 P)) :
    (nuPInf β γ).re ≤ P := by
  rw [SK.agreement] at hv
  have hv' : Tendsto (average β γ μ C) atTop (𝓝 (nuPInf β γ).re) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hv
  exact le_of_tendsto_of_tendsto hv' hb (hi.mono fun n h => average_le β γ μ C h.1 h.2)

/-- Taking the supremum over fixed angle pairs after taking the
pointwise ensemble limit preserves the upper bound. -/
theorem optimized_bound {P : ℝ}
    (hi : ∀ β γ : Fin p → ℝ,
      ∀ᶠ n in atTop, Integrable (fun ω => output β γ (C n ω)) (μ n) ∧
        Integrable (fun ω => optimum (C n ω)) (μ n))
    (hv : ∀ β γ : Fin p → ℝ,
      Tendsto (fun n => (average β γ μ C n : ℂ)) atTop (𝓝 (SK.value β γ)))
    (hb : Tendsto (best μ C) atTop (𝓝 P)) :
    (⨆ a : (Fin p → ℝ) × (Fin p → ℝ), (nuPInf a.1 a.2).re) ≤ P := by
  exact ciSup_le fun a => coefficient_bound a.1 a.2 μ C (hi a.1 a.2) (hv a.1 a.2) hb

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Ensemble
