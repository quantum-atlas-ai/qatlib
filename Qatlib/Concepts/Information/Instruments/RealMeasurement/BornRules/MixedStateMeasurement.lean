/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Born weights of finite real ensembles

A weighted finite ensemble of pure vectors assigns a Born weight to each
real POVM effect. For normalized vectors and normalized ensemble weights,
the weights over a complete family of effects sum to one.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Qatlib.Concepts.RealMeasurement

namespace MixedStateMeasurement

open ProjectiveMeasurementAxioms
open PovmAxioms

/-- Born weight of a POVM element on a finite pure-state ensemble. -/
noncomputable def ensembleWeight {m n : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k, w k * qinner (ψ k) (E.mulVec (ψ k))

/-- A nonnegative ensemble gives nonnegative weight to a PSD effect. -/
lemma ensembleWeight_nonneg {m n : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hw : ∀ k, 0 ≤ w k) (hE : IsPSD E) :
    0 ≤ ensembleWeight w ψ E := by
  unfold ensembleWeight
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (hE (ψ k)))

/-- The single-vector ensemble recovers the pure-vector Born weight. -/
lemma ensembleWeight_single {n : Nat}
    (ψ : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) :
    ensembleWeight (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 1 => ψ) E = qinner ψ (E.mulVec ψ) := by
  simp [ensembleWeight]

/-- A complete family of effects has total weight equal to the weighted vector norms. -/
lemma ensembleWeight_completeness {m n k : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hw : (∑ k, w k) = 1)
    (hψ : ∀ k, normSq (ψ k) = 1)
    (hEsum : (∑ i, E i) = 1) :
    (∑ i, ensembleWeight w ψ (E i)) = 1 := by
  calc
    (∑ i, ensembleWeight w ψ (E i))
        = ∑ i, ∑ k, w k * qinner (ψ k) ((E i).mulVec (ψ k)) := by
      rfl
    _ = ∑ k, ∑ i, w k * qinner (ψ k) ((E i).mulVec (ψ k)) := by
      rw [Finset.sum_comm]
    _ = ∑ k, w k * ∑ i, qinner (ψ k) ((E i).mulVec (ψ k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    _ = ∑ k, w k * qinner (ψ k) (ψ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← PovmAxioms.povm_completeness E hEsum (ψ k)]
    _ = ∑ k, w k * normSq (ψ k) := by
      rfl
    _ = ∑ k, w k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hψ k]
      ring
    _ = 1 := hw

/-- Normalized ensemble and effect families give a normalized Born distribution. -/
theorem ensemble_born_distribution {m n k : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hψ : ∀ k, normSq (ψ k) = 1)
    (hPSD : ∀ i, IsPSD (E i))
    (hEsum : (∑ i, E i) = 1) :
    (∀ i, 0 ≤ ensembleWeight w ψ (E i)) ∧
      (∑ i, ensembleWeight w ψ (E i)) = 1 := by
  exact ⟨fun i => ensembleWeight_nonneg w ψ (E i) hw0 (hPSD i),
    ensembleWeight_completeness w ψ E hw1 hψ hEsum⟩

end MixedStateMeasurement

end Qatlib.Concepts.RealMeasurement
