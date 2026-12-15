/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCoreDefs
public import QuantumInfo.Channels.Unbundled
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.MeasuredMetropolisChannel
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PhyslibStates
public import Qatlib.Concepts.Dynamics.Thermal.GibbsMetropolis.RationalBath.DiagonalMetropolisKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.ODE.Gronwall
public import QuantumInfo.ForMathlib.HermitianMat.Inner
public import QuantumInfo.Entropy.DPI
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCore

@[expose] public section

/-!
# Relative-entropy monotonicity for Lindblad evolution

`lindbladCPTPMap` bundles nonnegative-time evolution as a completely positive trace-preserving
map. `relativeEntropy_eq_qRelativeEnt` identifies the local real-valued trace formula with the
real value of Physlib's quantum relative entropy when the reference density matrix is positive
definite.

Data processing then shows that relative entropy with respect to a full-rank stationary density
operator does not increase under Lindblad evolution. The final theorem specializes this
conclusion to `KMSNormalForm`, following the entropy monotonicity principle of [Lindblad1975].

## Main statements

* `relativeEntropy_eq_qRelativeEnt`: bridge the local and bundled entropy definitions.
* `lindbladSemigroup_relativeEntropy_le`: prove monotonicity toward a stationary full-rank
  reference.
* `kmsNormalForm_relativeEntropy_le`: specialize monotonicity to KMS normal form.

## References

* [Lindblad, 1975][Lindblad1975]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore

set_option autoImplicit false

open Matrix Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Filter
open scoped Topology

/-- The Lindblad evolution at nonnegative time, bundled as a completely positive
trace-preserving map. -/
noncomputable def lindbladCPTPMap {D : ℕ} (G : GKSL D) (t : ℝ) (ht : 0 ≤ t) :
    CPTPMap (Fin D) (Fin D) where
  toLinearMap := lindbladSemigroupMap G t ht
  cp := lindbladSemigroupMap_cp G t ht
  TP := trace_lindbladSemigroup G t

/-- For density operators and a positive-definite reference, the local relative entropy equals
the real value of Physlib's quantum relative entropy under the density-matrix equivalence. -/
theorem relativeEntropy_eq_qRelativeEnt {D : ℕ} {σ ρ : Operator D}
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) (hfull : ρ.PosDef) :
    relativeEntropy σ ρ = (qRelativeEnt
      (Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState (Fin D) ⟨σ,hσ⟩)
      (Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState (Fin D) ⟨ρ,hρ⟩)).toReal := by
  let s := Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState (Fin D) ⟨σ,hσ⟩
  let r := Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState (Fin D) ⟨ρ,hρ⟩
  have hf : r.M.NonSingular := HermitianMat.nonSingular_of_posDef hfull
  have hk : r.M.ker ≤ s.M.ker := by
    let := hf
    rw [HermitianMat.nonSingular_ker_bot]
    exact bot_le
  change relativeEntropy σ ρ = (qRelativeEnt s r).toReal
  simp only [qRelativeEnt, SandwichedRelRentropy, zero_lt_one, hk, ↓reduceIte]
  rfl

/-- Relative entropy to a full-rank stationary density reference cannot increase under
nonnegative-time Lindblad evolution [Lindblad1975]. -/
theorem lindbladSemigroup_relativeEntropy_le {D : ℕ} (G : GKSL D) {ρ σ : Operator D}
    (hρ : IsDensityOperator ρ) (hfull : ρ.PosDef) (hstationary : IsStationary G ρ)
    (hσ : IsDensityOperator σ) (t : ℝ) (ht : 0 ≤ t) :
    relativeEntropy (lindbladSemigroup G t σ) ρ ≤ relativeEntropy σ ρ := by
  let r := Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState (Fin D) ⟨ρ,hρ⟩
  let s := Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState (Fin D) ⟨σ,hσ⟩
  let Φ := lindbladCPTPMap G t ht
  have hτ := lindbladSemigroup_isDensityOperator G t ht σ hσ
  let τ :=
      Qatlib.Foundations.PureStateMath.BornBridge.densityMatrixEquivMState
      (Fin D) ⟨lindbladSemigroup G t σ,hτ⟩
  have hsr : Φ r = r := by
    apply MState.ext_m
    change lindbladSemigroup G t ρ = ρ
    exact hstationary t ht
  have hss : Φ s = τ := by
    apply MState.ext_m
    rfl
  have h := sandwichedRenyiEntropy_DPI_eq_one s r Φ
  change qRelativeEnt (Φ s) (Φ r) ≤ qRelativeEnt s r at h
  rw [hsr, hss] at h
  let : r.M.NonSingular := HermitianMat.nonSingular_of_posDef hfull
  have hn : qRelativeEnt s r ≠ ⊤ := qRelativeEnt_ne_top
  have hr := ENNReal.toReal_mono hn h
  change (qRelativeEnt τ r).toReal ≤ (qRelativeEnt s r).toReal at hr
  rw [← relativeEntropy_eq_qRelativeEnt hτ hρ hfull,
    ← relativeEntropy_eq_qRelativeEnt hσ hρ hfull] at hr
  exact hr

/-- Relative entropy to a reference in KMS normal form cannot increase under nonnegative-time
Lindblad evolution. -/
theorem kmsNormalForm_relativeEntropy_le {D : ℕ} (G : GKSL D) {ρ σ : Operator D}
    (hnormal : KMSNormalForm G ρ) (hσ : IsDensityOperator σ) (t : ℝ) (ht : 0 ≤ t) :
    relativeEntropy (lindbladSemigroup G t σ) ρ ≤ relativeEntropy σ ρ :=
  lindbladSemigroup_relativeEntropy_le G hnormal.1 hnormal.2.1
    (stationary_of_kmsNormalForm G ρ hnormal) hσ t ht
end Qatlib.Concepts.LindbladFlow.GkslSemigroup
