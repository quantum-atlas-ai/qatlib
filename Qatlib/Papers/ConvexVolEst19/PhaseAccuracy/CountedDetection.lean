/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.CountedPhaseReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counted phase detection and reflection for a separated walk spectrum

For [ChakrabartiEtAl2019VolEst], Lemma 4.7 and Corollary 4.1
([arXiv v3](https://arxiv.org/abs/1908.03903v3)), we use finite unitary matrices and circular
phase distance. Each phase register has size `2^a`. The controlled-walk count includes inverse
calls in the reflection. The Euclidean error estimate holds on the span of a separated
orthonormal eigenfamily. The reflection takes signs +1 on the target and −1 on its complement.
This module assumes a phase gap and does not obtain it from a continuous hit-and-run walk.
-/

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators

namespace Qatlib.Papers.ConvexVolEst19.PhaseAccuracy

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The evaluated detection word fixes the zero-phase input and suppresses each all-zero
readout coordinate of a separated eigenstate by `(1/2)^k`. Its exact controlled-walk
query count is `k * (2^a - 1)`. -/
theorem counted_detection_accuracy (a k : ℕ) (η : ℝ) (hη : 0 < η)
    (hsize : 1 ≤ ((2 ^ a : ℕ) : ℝ) * η) (W : Matrix I I ℂ) :
    let M := 2 ^ a
    let detect := evaluate (parallelOracle (controlOracle W)) (phaseDetectionWord M k)
    adjointQueryCount (phaseDetectionWord (I := I) M k) = k * (M - 1) ∧
      (∀ v : QState I, ApplyGate W v = v →
        ApplyGate detect (phaseReflectionEmbed M k v) = phaseReflectionEmbed M k v) ∧
      (∀ (φ : ℝ) (v : QState I),
        ApplyGate W v = Complex.exp (2 * Real.pi * Complex.I * φ) • v →
        η ≤ phaseDistance φ 0 → ∀ i : I,
        ‖ApplyGate detect (phaseReflectionEmbed M k v)
            (phaseZeroIndex M k (by positivity), false, i)‖ ≤ (1 / 2 : ℝ)^k * ‖v i‖) := by
  dsimp only
  have hM : 0 < (2 ^ a : ℕ) := by positivity
  refine ⟨(phaseDetectionWord_resources (I := I) _ k hM).2.1, ?_, ?_⟩
  · intro v hv
    have he := phaseDetectionWord_eigenstate _ k hM W v 0 (by simpa using hv)
    rw [he]
    funext ⟨x, b, i⟩
    have hzero : phaseDistance 0 0 = 0 := by norm_num [phaseDistance]
    have hz := qpeKernel_zero_distance _ hM 0 hzero
    cases b with
    | true => simp [phaseKernelPacket, phaseReflectionEmbed]
    | false =>
      by_cases hx : ∀ j, (x j).val = 0
      · have hx' : x = phaseZeroIndex (2 ^ a) k hM := funext fun j => Fin.ext (hx j)
        subst x
        simp [phaseKernelPacket, phaseReflectionEmbed, hz, phaseZeroIndex, Ket]
      · obtain ⟨j, hj⟩ := not_forall.mp hx
        have hn : x j ≠ 0 := fun heq => hj (by rw [heq]; rfl)
        have hx' : ¬∀ j, x j = 0 := fun h => hn (h j)
        have hp : (∏ j : Fin k, qpeKernel (2 ^ a) 0 (x j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz]; simp [Ket, hn])
        simp [phaseKernelPacket, phaseReflectionEmbed, hx', hp]
  · intro φ v hv hgap i
    rw [phaseDetectionWord_eigenstate _ k hM W v φ hv]
    simp only [phaseKernelPacket, phaseZeroIndex, Bool.false_eq_true, ite_false,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_mul, norm_pow]
    have hkernel := phase_detection_zero_label_gap_bound _ hM φ η hη hgap
    have hhalf : 1 / (2 * ((2 ^ a : ℕ) : ℝ) * η) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [hsize]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hkernel.trans hhalf) _) (norm_nonneg _)

/-- A single counted reflection word meets the requested relative Euclidean error budget
uniformly on the span of the separated eigenfamily. It uses exactly `2*k*(2^a-1)` controlled
walk or inverse-walk calls when `2*(1/2)^k ≤ ε`. -/
theorem counted_reflection_accuracy {J : Type} [Fintype J] [DecidableEq J]
    (j₀ : J) (v : J → QState I) (φ : J → ℝ) (W : Matrix I I ℂ)
    (a k : ℕ) (ha : 0 < a) (η ε : ℝ) (hη : 0 < η)
    (hsize : 1 ≤ ((2 ^ a : ℕ) : ℝ) * η) (hbudget : 2 * (1 / 2 : ℝ)^k ≤ ε)
    (hW : W ∈ Matrix.unitaryGroup I ℂ)
    (horth : ∀ i j, Inner (v i) (v j) = if i = j then 1 else 0)
    (heigen : ∀ j, ApplyGate W (v j) = Complex.exp (2 * Real.pi * Complex.I * φ j) • v j)
    (hzero : φ j₀ = 0) (hgap : ∀ j, j ≠ j₀ → η ≤ phaseDistance (φ j) 0) :
    let M := 2 ^ a
    adjointQueryCount (phaseReflectionWord (I := I) M k) = 2 * k * (M - 1) ∧
      ∀ c : J → ℂ,
        let ψ := ∑ j, c j • v j
        ‖toEuclidean_fromVec (phaseReflectionState W M k ψ -
          phaseReflectionEmbed M k (ApplyGate (ReflectionAbout (outerProduct (v j₀))) ψ))‖ ≤
          ε * ‖toEuclidean_fromVec ψ‖ := by
  dsimp only
  have hM : 2 ≤ (2 ^ a : ℕ) := by
    simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ a by omega))
  refine ⟨(phase_reflection_actual_queries_and_macros (I := I) _ k hM).2.1, ?_⟩
  intro c
  have hhalf : 1 / (2 * ((2 ^ a : ℕ) : ℝ) * η) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hsize]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * ((2 ^ a : ℕ) : ℝ) * η))
    hhalf k
  exact (phase_reflection_reachable_source_error J j₀ v φ W _ k η hM hη hW
    horth heigen hzero hgap c).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hbudget) (norm_nonneg _))

end Qatlib.Papers.ConvexVolEst19.PhaseAccuracy
