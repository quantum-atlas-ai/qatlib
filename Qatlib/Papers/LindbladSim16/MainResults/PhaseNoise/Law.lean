/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Separation

@[expose] public section

/-!
# Moments of finite independent draws used for phase noise
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Qatlib.Foundations.PureStateMath

variable {I J K : Type} {n m a b k g : ℕ} {t : ℝ}

/-- A normalized finite probability table for a prepared record. -/
structure Law (I : Type) [Fintype I] where
  /-- Probability of a basis outcome. -/
  mass : I → ℝ
  /-- Every record has nonnegative probability. -/
  nonneg : ∀ x, 0 ≤ mass x
  /-- The full record is sampled without postselection. -/
  normalized : ∑ x, mass x = 1

namespace Law

variable [Fintype I] [Fintype J]


/-- Real moment of a finite table. -/
def mean (μ : Law I) (f : I → ℝ) := ∑ i, μ.mass i * f i

theorem mean_one (μ : Law I) : μ.mean (fun _ => 1) = 1 := by
  simp [mean,μ.normalized]

theorem mean_congr (μ : Law I) {f g : I → ℝ} (h : ∀ i, f i = g i) :
    μ.mean f = μ.mean g := congrArg μ.mean (funext h)

/-- Two independent records. -/
def pair (μ : Law I) (ν : Law J) : Law (I × J) where
  mass x := μ.mass x.1 * ν.mass x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [←Finset.mul_sum,ν.normalized,mul_one,μ.normalized]

theorem pair_mean (μ : Law I) (ν : Law J) (f : I × J → ℝ) :
    (μ.pair ν).mean f = μ.mean (fun i => ν.mean (fun j => f (i,j))) := by
  rw [mean,Fintype.sum_prod_type]
  simp only [mean,pair,Finset.mul_sum,mul_assoc]

theorem independent (μ : Law I) (ν : Law J) (f : I → ℝ) (g : J → ℝ) :
    (μ.pair ν).mean (fun x => f x.1*g x.2) = μ.mean f * ν.mean g := by
  rw [pair_mean]
  unfold mean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq I]

/-- A family of independent records, allowing a different law at each index. -/
def bundle (μ : I → Law J) : Law (I → J) where
  mass x := ∏ i, (μ i).mass (x i)
  nonneg x := Finset.prod_nonneg fun _ _ => nonneg _ _
  normalized := by
    rw [← Fintype.prod_sum (fun i j => (μ i).mass j)]
    simp [normalized]

theorem bundle_mean (μ : I → Law J) (f : I → J → ℝ) :
    (bundle μ).mean (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).mean (f i) := by
  simp only [mean,bundle,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => (μ i).mass j * f i j)).symm

end Law

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
