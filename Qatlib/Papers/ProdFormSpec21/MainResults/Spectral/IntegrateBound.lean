/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpectralRates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating a continuous scalar majorant on the evolution interval
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- The scalar majorant of a matrix derivative integrates
to a bound on the distance of the endpoints. No continuity
of a selected matrix derivative is needed. -/
theorem integrated_bound (hη : ContinuousOn η (Icc (0:ℝ) 1))
    (hh : ∀ s ∈ Icc (0:ℝ) 1, ∃ Y, HasDerivAt K Y s ∧ ‖Y‖ ≤ η s) :
    ‖K 1-K 0‖ ≤ ∫ s in (0:ℝ)..1, η s := by
  let f := fun t : ℝ => η (max 0 (min t 1))
  have hc : Continuous f := hη.comp_continuous
    ((continuous_const).max (continuous_id.min continuous_const))
    (fun t => ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = η t := by
    rw [show f t = η (max 0 (min t 1)) from rfl,min_eq_left ht.2,max_eq_right ht.1]
  let B := fun t : ℝ => ∫ s in (0:ℝ)..t, f s
  have hb (t : ℝ) : HasDerivAt B (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => K t-K 0) (deriv K s) s ∧ ‖deriv K s‖ ≤ f s := by
    obtain ⟨Y,hy,hn⟩ := hh s hs
    rw [hy.deriv,he s hs]
    exact ⟨hy.sub_const _,hn⟩
  have ht : ContinuousOn (fun t => K t-K 0) (Icc (0:ℝ) 1) :=
    fun s hs => (hd s hs).1.continuousAt.continuousWithinAt
  have hz : ‖K 0-K 0‖ ≤ B 0 := by simp [B]
  have ha := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f' := deriv K) ht (fun s hs => (hd s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    hz hb (fun s hs => (hd s (Ico_subset_Icc_self hs)).2) (x := 1) ⟨zero_le_one,le_rfl⟩
  refine ha.trans_eq (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => he t ht

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
