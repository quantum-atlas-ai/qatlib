/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ThermalRate98.MainResults.PhysicalRateFormula
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Abel regularization of the finite thermal flux integral

For the physical flux correlation of [LidarWang1999], Eqs. (8)–(16),
exponential damping makes the infinite time integral absolutely integrable.
The real part has a rational spectral formula and tends to zero as damping
is removed for a fixed finite Hamiltonian. Equal-energy terms vanish, so no
assumption of a simple spectrum is needed. This order of limits keeps the
finite Hamiltonian fixed throughout.

[Fixed source](https://arxiv.org/abs/quant-ph/9807009v1).
-/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Qatlib.Papers.ThermalRate98.MainResults

open Qatlib.Papers.ThermalRate98.MainResults

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Eq. (9) rate with positive exponential damping and reactant factor `Qr`. -/
def abelThermalRate (Qr β ħ : ℝ) (H P : Matrix I I ℂ) (η : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), Complex.exp (-(η : ℂ) * t) *
    physicalFluxCorrelation β t ħ H P).re / Qr

/-- The real thermal weight of a pair, including its squared gap and squared surface overlap. -/
def thermalPairWeight (β en em : ℝ) (s : ℂ) : ℝ :=
  Real.exp (-(β * (en + em)) / 2) * (en - em)^2 * Complex.normSq s

/-- The real part of the damped phase integral is the Lorentzian kernel. -/
theorem damped_phase_real (η ω : ℝ) (hη : 0 < η) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (((-(η : ℂ)) + Complex.I * ω) * t)).re =
      η / (η^2 + ω^2) := by
  have hre : ((-(η : ℂ)) + Complex.I * ω).re < 0 := by simpa using neg_neg_of_pos hη
  rw [integral_exp_mul_complex_Ioi hre]
  simp [Complex.div_re, Complex.normSq_apply, pow_two]

/-- The Abel integral of the physical correlation is integrable and its real normalized value
is a finite Lorentzian sum in any unitary spectral frame. -/
theorem abel_thermal_rate_eq_spectral (Qr β ħ η : ℝ) (H V : Matrix I I ℂ)
    (E : I → ℝ) (h : I → ℂ) (hh : ∀ j, (h j).im = 0)
    (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hH : H = V * Matrix.diagonal (fun n => (E n : ℂ)) * Vᴴ) (hη : 0 < η) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(η : ℂ) * t) *
      physicalFluxCorrelation β t ħ H (Matrix.diagonal h)) (Ioi 0) ∧
    abelThermalRate Qr β ħ H (Matrix.diagonal h) η =
      (∑ n, ∑ m, thermalPairWeight β (E n) (E m) (∑ j, star (V j n) * V j m * h j) *
        (η / (η^2 + ((E m - E n) / ħ)^2))) / (ħ^2 * Qr) := by
  let weight := fun n m => thermalPairWeight β (E n) (E m)
    (∑ j, star (V j n) * V j m * h j)
  let ω := fun n m => (E m - E n) / ħ
  let term := fun n m (t : ℝ) => (weight n m : ℂ) *
    Complex.exp (((-(η : ℂ)) + Complex.I * (ω n m : ℂ)) * t)
  have hterm (n m : I) : IntegrableOn (term n m) (Ioi (0 : ℝ)) := by
    have hre : ((-(η : ℂ)) + Complex.I * (ω n m : ℂ)).re < 0 := by
      simpa using neg_neg_of_pos hη
    exact (integrableOn_exp_mul_complex_Ioi hre 0).const_mul _
  have hsum (n : I) : IntegrableOn (fun t => ∑ m, term n m t) (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun m _ => hterm n m
  have hfun : (fun t : ℝ => Complex.exp (-(η : ℂ) * t) *
      physicalFluxCorrelation β t ħ H (Matrix.diagonal h)) =
      fun t => ((ħ⁻¹)^2 : ℂ) * ∑ n, ∑ m, term n m t := by
    funext t
    rw [physical_flux_correlation_eq16 _ _ _ H V E h hh hV hH]
    rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    dsimp [term, weight, thermalPairWeight, ω]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    have hphase : ((-(η : ℂ)) + Complex.I * (((E m - E n) / ħ : ℝ) : ℂ)) * t =
        -(η : ℂ) * t + Complex.I * (((E m - E n) * t / ħ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hphase, Complex.exp_add]
    push_cast
    ring
  constructor
  · rw [hfun]
    exact (integrable_finsetSum _ fun n _ => hsum n).const_mul _
  · unfold abelThermalRate
    rw [hfun, integral_const_mul, integral_finsetSum _ (fun n _ => hsum n)]
    have hint (n : I) : (∫ t in Ioi (0 : ℝ), ∑ m, term n m t) =
        ∑ m, (weight n m : ℂ) *
          ∫ t in Ioi (0 : ℝ), Complex.exp (((-(η : ℂ)) + Complex.I * (ω n m : ℂ)) * t) := by
      rw [integral_finsetSum _ (fun m _ => hterm n m)]
      simp only [term, integral_const_mul]
    simp_rw [hint, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      map_sum, Complex.reCLM_apply, Complex.re_ofReal_mul, damped_phase_real _ _ hη]
    rw [inv_pow, ← div_eq_inv_mul, div_div]

/-- Removing the damping at fixed finite resolution gives rate zero, including when the
Hamiltonian has degenerate eigenspaces. No positivity hypothesis on the spectral gaps is needed. -/
theorem abel_thermal_rate_tendsto_zero (Qr β ħ : ℝ) (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (h : I → ℂ) (hh : ∀ j, (h j).im = 0) (hħ : ħ ≠ 0) :
    Tendsto (abelThermalRate Qr β ħ H (Matrix.diagonal h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨V, E, hV, hdiag⟩ := physical_hamiltonian_spectral_exists H hH
  let weight := fun n m => thermalPairWeight β (E n) (E m)
    (∑ j, star (V j n) * V j m * h j)
  let ω := fun n m => (E m - E n) / ħ
  have hterm (n m : I) :
      Tendsto (fun η : ℝ => weight n m * (η / (η^2 + ω n m^2))) (𝓝 0) (𝓝 0) := by
    by_cases hgap : E m = E n
    · simp [weight, thermalPairWeight, hgap]
    · have hw : ω n m ≠ 0 := div_ne_zero (sub_ne_zero.mpr hgap) hħ
      have hc : ContinuousAt (fun η : ℝ => weight n m * (η / (η^2 + ω n m^2))) 0 := by
        apply continuousAt_const.mul
        exact continuousAt_id.div ((continuousAt_id.pow 2).add continuousAt_const)
          (by simpa using pow_ne_zero 2 hw)
      simpa using hc.tendsto
  have hsum : Tendsto (fun η : ℝ => ∑ n, ∑ m, weight n m * (η / (η^2 + ω n m^2)))
      (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun n _ => tendsto_finsetSum Finset.univ fun m _ => hterm n m)
  have hlim := (hsum.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const
    (ħ^2 * Qr)
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (abel_thermal_rate_eq_spectral Qr β ħ η H V E h hh hV hdiag hη).2.symm

end Qatlib.Papers.ThermalRate98.MainResults
