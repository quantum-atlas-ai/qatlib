/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.QuantumChannelKraus
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.DensityMatrixEnsemble
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Composition of finite real Kraus maps

Composition of real Kraus maps is the map of the product family. The maps
preserve symmetry and quadratic-form nonnegativity. A complete family also
preserves trace, giving a closed class of trace-one matrix inputs.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement
namespace ChannelComposition

open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms
open DensityMatrixEnsemble

/-- The channel map is compatible with Kraus composition: applying `A` and
then `B` equals applying `comp A B`. -/
theorem channelMap_comp {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) :
    channelMap (comp A B) ρ = channelMap B (channelMap A ρ) := by
  unfold channelMap comp
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun q => (let p := finProdFinEquiv.symm q; B p.2 * A p.1) * ρ *
      (let p := finProdFinEquiv.symm q; B p.2 * A p.1).transpose)]
  simp only [Equiv.symm_apply_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.transpose_mul]
  simp [Matrix.mul_assoc]

/-- A transpose acting on the second input moves its matrix to the first input. -/
lemma qinner_mulVec_transpose {n : Nat}
    (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    qinner x (A.mulVec y) = qinner (A.transpose.mulVec x) y := by
  change x ⬝ᵥ (A.mulVec y) = (A.transpose.mulVec x) ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec]
  rw [Matrix.mulVec_transpose]

/-- A real Kraus map commutes with transpose. -/
theorem channelMap_transpose {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) (hρ : ρ.transpose = ρ) :
    (channelMap A ρ).transpose = channelMap A ρ := by
  unfold channelMap
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hρ]
  simp [Matrix.mul_assoc]

/-- Real Kraus sums preserve quadratic-form nonnegativity. -/
theorem channelMap_psd {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) (hρ : IsPSD ρ) :
    IsPSD (channelMap A ρ) := by
  intro x
  unfold channelMap
  rw [Matrix.sum_mulVec]
  rw [PovmAxioms.qinner_sum]
  apply Finset.sum_nonneg
  intro i _
  calc
    0 ≤ qinner ((A i).transpose.mulVec x)
        (ρ.mulVec ((A i).transpose.mulVec x)) := hρ _
    _ = qinner x ((A i * ρ * (A i).transpose).mulVec x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (qinner_mulVec_transpose (A i) x
        (ρ.mulVec ((A i).transpose.mulVec x))).symm

/-- For a complete real Kraus family the output trace equals the input trace. -/
theorem channelMap_trace {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    (channelMap A ρ).trace = ρ.trace :=
  trace_channelMap A hA ρ

/-- Symmetry, quadratic-form nonnegativity and unit trace for a finite real matrix. -/
def IsDensityLike {n : Nat} (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ρ.transpose = ρ ∧ IsPSD ρ ∧ ρ.trace = 1

/-- A complete real Kraus map preserves the symmetric PSD trace-one conditions. -/
theorem channelMap_preserves_densityLike {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : IsDensityLike ρ) :
    IsDensityLike (channelMap A ρ) := by
  rcases hρ with ⟨hsym, hpsd, htrace⟩
  exact ⟨channelMap_transpose A ρ hsym,
    channelMap_psd A ρ hpsd,
    by rw [channelMap_trace A hA ρ, htrace]⟩

/-- The composed Kraus family is complete when each constituent is complete. -/
theorem comp_isKrausSet {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    IsKrausSet (comp A B) :=
  isKrausSet_comp A B hA hB

/-- A complete Kraus map preserves the trace formula for an ensemble matrix. -/
theorem channelMap_ensDensity_trace {m n r : Nat}
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A)
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ) :
    (channelMap A (ensDensity w ψ)).trace = ∑ k, w k * normSq (ψ k) := by
  rw [channelMap_trace A hA, trace_ensDensity]

/-- The composite map preserves the symmetric PSD trace-one conditions. -/
theorem channelMap_comp_preserves_densityLike {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B)
    {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : IsDensityLike ρ) :
    IsDensityLike (channelMap (comp A B) ρ) := by
  rw [channelMap_comp]
  exact channelMap_preserves_densityLike B hB
    (channelMap_preserves_densityLike A hA hρ)

end ChannelComposition
end Qatlib.Concepts.RealMeasurement
