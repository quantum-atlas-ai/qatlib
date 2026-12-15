/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section

/-!
# Time evolution in the history subspace

In [AharonovEtAl2007Adiabatic], Claim 3.9, the proof reduces the
Schrödinger evolution to the invariant history subspace. We show that a fixed
intertwiner of continuous paths also intertwines their time-ordered propagators.
For an isometric history embedding the phase-adjusted Euclidean error is
exactly the same in history coordinates and in the physical space. The
quantitative adiabatic estimate is a separate step.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open MeasureTheory (volume)
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabEquiv04.MainResults.Model (l2Dist normSq_isometry)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A fixed matrix intertwining two continuous generators intertwines their
time-ordered propagators, even when the spaces have different dimensions. -/
theorem ordered_evolution_intertwines {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : ℝ → Matrix ι ι ℂ) (B : ℝ → Matrix κ κ ℂ)
    (hA : Continuous A) (hB : Continuous B) (V : Matrix ι κ ℂ)
    (hV : ∀ u, A u * V = V * B u) (s t : ℝ) :
    orderedEvolution A s t * V = V * orderedEvolution B s t := by
  let post := LinearMap.toContinuousLinearMap (mulRightLinearMap ι ℂ V)
  let pre := LinearMap.toContinuousLinearMap (mulLeftLinearMap κ ℂ V)
  have hterm (m : ℕ) (r : ℝ) :
      orderedDysonTerm A s m r * V = V * orderedDysonTerm B s m r := by
    induction m generalizing r with
    | zero => simp [orderedDysonTerm]
    | succ m ih =>
      have hdA := orderedDysonTerm_continuous A hA s m
      have hdB := orderedDysonTerm_continuous B hB s m
      have hcA : Continuous (fun u => -(A u * orderedDysonTerm A s m u)) := by fun_prop
      have hcB : Continuous (fun u => -(B u * orderedDysonTerm B s m u)) := by fun_prop
      simp only [orderedDysonTerm]
      change post (∫ u in s..r, -(A u * orderedDysonTerm A s m u)) =
        pre (∫ u in s..r, -(B u * orderedDysonTerm B s m u))
      rw [← post.intervalIntegral_comp_comm (hcA.intervalIntegrable (μ := volume) s r),
        ← pre.intervalIntegral_comp_comm (hcB.intervalIntegrable (μ := volume) s r)]
      apply intervalIntegral.integral_congr
      intro u _
      change -(A u * orderedDysonTerm A s m u) * V =
        V * -(B u * orderedDysonTerm B s m u)
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, ih u,
        ← Matrix.mul_assoc, hV u, Matrix.mul_assoc]
  change post (∑' m, orderedDysonTerm A s m t) = pre (∑' m, orderedDysonTerm B s m t)
  rw [post.map_tsum (orderedDysonTerm_summable A hA s t),
    pre.map_tsum (orderedDysonTerm_summable B hB s t)]
  exact tsum_congr (fun m => hterm m t)

/-- For a time scale `T`, Schrödinger evolution in history coordinates lifts to
the physical evolution starting from the corresponding embedded state. -/
theorem schrodinger_history_evolution {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (H : ℝ → Matrix ι ι ℂ) (K : ℝ → Matrix κ κ ℂ)
    (hH : Continuous H) (hK : Continuous K) (V : Matrix ι κ ℂ)
    (hV : ∀ u, H u * V = V * K u) (T s t : ℝ) (x : κ → ℂ) :
    orderedEvolution (fun u => (Complex.I * (T : ℂ)) • H u) s t *ᵥ (V *ᵥ x) =
      V *ᵥ (orderedEvolution (fun u => (Complex.I * (T : ℂ)) • K u) s t *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  exact ordered_evolution_intertwines
    (fun u => (Complex.I * (T : ℂ)) • H u) (fun u => (Complex.I * (T : ℂ)) • K u)
    (by fun_prop) (by fun_prop) V
    (fun u => by rw [Matrix.smul_mul, Matrix.mul_smul, hV u]) s t

/-- A fixed isometric history embedding preserves the Euclidean distance
between the phase-adjusted Schrödinger state and the target state. -/
theorem schrodinger_history_error {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (H : ℝ → Matrix ι ι ℂ) (K : ℝ → Matrix κ κ ℂ)
    (hH : Continuous H) (hK : Continuous K) (V : Matrix ι κ ℂ)
    (hV : ∀ u, H u * V = V * K u) (hIso : Vᴴ * V = 1)
    (T s t : ℝ) (x y : κ → ℂ) (z : ℂ) :
    l2Dist (z • (orderedEvolution (fun u => (Complex.I * (T : ℂ)) • H u) s t *ᵥ
      (V *ᵥ x))) (V *ᵥ y) =
    l2Dist (z • (orderedEvolution (fun u => (Complex.I * (T : ℂ)) • K u) s t *ᵥ x)) y := by
  simp only [l2Dist]
  rw [schrodinger_history_evolution H K hH hK V hV T s t x,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, normSq_isometry V hIso]

end Qatlib.Papers.AdiabEquiv04.MainResults
