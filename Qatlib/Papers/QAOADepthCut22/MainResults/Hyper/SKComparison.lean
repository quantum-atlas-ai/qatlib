/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Ratio
public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Agreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Comparing with the optimum of the actual SK ensemble

The finite averaged maximum bounds the Born mean for the law of
Eq. (6.1). The limit of the classical maxima is the remaining
external input in the comparison before Eq. (7.2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Ensemble

open Definitions Filter Topology MeasureTheory

variable {n p : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem coordinate (h₁ : ∫ y, y^2 ∂μ = 1) (e : Cavity.Bond n) :
    Integrable (fun J => J e) (Cavity.couplings μ n) := by
  have hi : Integrable id μ := (Cavity.second_moment h₁).integrable (by norm_num)
  exact ((measurePreserving_eval (α := fun _ : Cavity.Bond n => ℝ) (fun _ => μ) e).integrable_comp
    hi.aestronglyMeasurable).mpr hi

private theorem cost_integrable (h₁ : ∫ y, y^2 ∂μ = 1) (x : Fin n → Bool) :
    Integrable (fun J => Cavity.cost J x / n) (Cavity.couplings μ n) := by
  unfold Cavity.cost
  refine Integrable.div_const (Integrable.div_const (integrable_finsetSum _ fun e _ => ?_) _) _
  exact (coordinate h₁ e).mul_const _

private theorem finite_maximum (h₁ : ∫ y, y^2 ∂μ = 1) (s : Finset (Fin n → Bool))
    (hs : s.Nonempty) :
    Integrable (fun J => s.sup' hs (fun x => Cavity.cost J x / n)) (Cavity.couplings μ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s _ ih =>
    by_cases he : s.Nonempty
    · simp only [Finset.sup'_insert he]
      exact (cost_integrable h₁ a).sup (ih he)
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      subst s
      simp only [show insert a (∅ : Finset (Fin n → Bool)) = {a} from rfl, Finset.sup'_singleton]
      exact cost_integrable h₁ a

/-- Each maximum is integrable under the product law of the circuit average. -/
theorem optimum_integrable (h₁ : ∫ y, y^2 ∂μ = 1) (n : ℕ) :
    Integrable (fun J => optimum (Cavity.cost J)) (Cavity.couplings μ n) :=
  finite_maximum h₁ _ Finset.univ_nonempty

/-- Mean maximum energy per spin using one coupling per unordered pair. -/
def meanOptimum (μ : Measure ℝ) (n : ℕ) :=
  ∫ J, optimum (Cavity.cost J) ∂Cavity.couplings μ n

variable (β γ : Fin p → ℝ) {P : ℝ}

/-- Samplewise comparison under the product law after integration. -/
theorem mean_le_optimum (h₁ : ∫ y, y^2 ∂μ = 1) (hn : 0 < n) :
    Cavity.average β γ μ n ≤ meanOptimum μ n :=
  integral_mono (Cavity.instance_integrable β γ h₁ hn) (optimum_integrable h₁ n)
    (fun J => pointwise β γ (Cavity.cost J))

/-- One fixed angle pair cannot outperform the limiting classical
optimum. Only the classical limit is supplied externally. -/
theorem iid_bound (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1)
    (hP : Tendsto (meanOptimum μ) atTop (𝓝 P)) : (nuPInf β γ).re ≤ P :=
  le_of_tendsto_of_tendsto (Cavity.real_limit β γ h₀ h₁).1 hP
    ((eventually_gt_atTop (0:ℕ)).mono fun _ hn => mean_le_optimum β γ h₁ hn)

/-- The bound also holds for the supremum over the angles
after taking the degree limit, as in Eq. (5.2). -/
theorem iid_optimized (p : ℕ) (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1)
    (hP : Tendsto (meanOptimum μ) atTop (𝓝 P)) :
    (⨆ a : (Fin p → ℝ) × (Fin p → ℝ), (nuPInf a.1 a.2).re) ≤ P :=
  ciSup_le fun a => iid_bound a.1 a.2 h₀ h₁ hP

/-- All-positive instances are fully satisfiable but their QAOA
fraction at fixed angles is at most one half plus (P+δ)/√D for all
sufficiently large degrees. The margin δ is arbitrary and positive. -/
theorem iid_satisfiable (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1)
    (hP : Tendsto (meanOptimum μ) atTop (𝓝 P)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Nonempty E] {H : E → Finset V} (_ : uniform H 1)
      (_ : regular H D) (_ : largeGirth H p),
      score H (fun _ => false) (fun _ => false) = (Fintype.card E : ℝ) ∧
      fraction H (fun _ => false) D β γ < 1/2 + (P + δ) / Real.sqrt D := by
  have hc := iid_bound β γ h₀ h₁ hP
  filter_upwards [eventually_gt_atTop (0:ℕ),ratio_limit β γ hδ] with D hD he
  intro V E _ _ _ _ _ H hu hd hg
  refine ⟨(satisfiable H).1,?_⟩
  have h := (abs_lt.mp (he hu hd hg (fun _ => false))).2
  have hs : 0 < Real.sqrt D := by positivity
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hs]
  linarith only [h,hc]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Ensemble
