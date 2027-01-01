/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalFilter
public import Qatlib.Papers.QImagTime19.MainResults.OutsideTest

@[expose] public section

/-!
# From correlation length to a local QITE step

Use the actual normalized imaginary-time update, the observable
correlation hypothesis of arXiv:1901.07653v3, Equation (24), and
the outside partial trace. This proves the state-vector estimate
of Equation (32) directly. It does not use a small change of the
marginal on the sites where the nonunitary filter acts.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport (manhattan neighborhood
  mem_neighborhood subset_neighborhood)

variable {N d : ℕ}

/-- Separation between the original term and the exterior of T,
measured on the given lattice. -/
def Gap (p : Fin N ↪ (Fin d → ℤ)) (S T : Finset (Fin N)) (v : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ T, v ≤ (manhattan (p j) (p i) : ℝ)

/-- Equation (24) restricted to observables on disjoint physical supports.
The first may act anywhere on S, the second anywhere outside T. -/
def Clustering (p : Fin N ↪ (Fin d → ℤ)) (C : ℝ) (ψ : State (Bits N)) : Prop :=
  ∀ S T : Finset (Fin N), S ⊆ T → ∀ v : ℝ, 0 ≤ v → Gap p S T v →
    ∀ A, Supported S A → A.IsHermitian →
    ∀ B, (exterior (splitSites T) B).IsHermitian →
      ‖connectedCorrelation ψ A (exterior (splitSites T) B)‖ ≤
        ‖A‖ * ‖exterior (splitSites T) B‖ * Real.exp (-v / C)

/-- The old all-operator interface gives the spatial hypothesis whenever
its separation function is consistent with the actual support geometry. -/
theorem of_separation {p : Fin N ↪ (Fin d → ℤ)} {C : ℝ} (hC : 0 < C)
    {ψ : State (Bits N)} {sep : Matrix (Bits N) (Bits N) ℂ → Matrix (Bits N) (Bits N) ℂ → ℝ}
    (hc : CorrelationLengthBound sep C ψ)
    (hs : ∀ S T : Finset (Fin N), S ⊆ T → ∀ v, 0 ≤ v → Gap p S T v →
      ∀ A, Supported S A → ∀ B, v ≤ sep A (exterior (splitSites T) B)) :
    Clustering p C ψ := by
  intro S T hst v hv hg A ha _ B _
  exact (hc _ _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (hs S T hst v hv hg A ha B)) hC.le)) (by positivity))

/-- The physical ball guarantees the separation used in Equation (24). -/
theorem outside_gap (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (v : ℝ) :
    Gap p S (neighborhood p S v) v := by
  intro i hi j hj
  exact le_of_not_ge fun e => hj (mem_neighborhood.mpr ⟨i,hi,e⟩)

variable {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)} {C τ v : ℝ}
  {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ}

/-- Correlation decay controls the response of every Hermitian
contraction supported outside the chosen neighborhood. -/
theorem outside_test (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1 / 2)
    {T : Finset (Fin N)} (hst : S ⊆ T) (hv : 0 ≤ v) (hg : Gap p S T v) :
    let e := splitSites T
    ∀ B, (exterior e B).IsHermitian → ‖exterior e B‖ ≤ 1 →
      ‖(B * (marginal e (imaginaryStep H τ ψ) - marginal e ψ)).trace‖ ≤
        Real.exp 2 * Real.exp (-v / C) := by
  intro e B hb hB
  have hA : (effect H τ).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self _).1
  have hcomm : Commute (exterior e B) (filterOp H τ) := by
    obtain ⟨X,hX⟩ := enlarge hst hs
    rw [hX]
    exact commute_filter _ _ _ _
  have hcov := hc S T hst v hv hg (effect H τ) (supported_effect hs τ).2 hA B hb
  have hw := weight_pos H τ hψ
  rw [← correlation e τ B hψ hcomm, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hw] at hcov
  apply le_of_mul_le_mul_left _ hw
  refine hcov.trans ?_
  rw [← mul_assoc, mul_comm (weight H τ ψ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hB).trans
    (penalty hH ht hψ).1) (Real.exp_pos _).le

/-- The change of the untouched marginal in the full trace norm.
The exponential factor `exp 2` bounds normalization and is less than eight. -/
theorem outside_bound (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1 / 2)
    {T : Finset (Fin N)} (hst : S ⊆ T) (hv : 0 ≤ v) (hg : Gap p S T v) :
    let e := splitSites T
    traceDist (marginal e (imaginaryStep H τ ψ)) (marginal e ψ) ≤
      Real.exp 2 * Real.exp (-v / C) := by
  intro e
  apply OutsideTest.test_bound
  intro B _ hb hB
  exact outside_test hψ hc hs hH ht hst hv hg B hb hB

/-- One single unitary restricted to the chosen physical neighborhood
approximates the normalized update with the constant in Equation (32). -/
theorem step (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v) :
    ∃ U : Matrix (Bits N) (Bits N) ℂ,
      LocalUnitary (splitSites (neighborhood p S v)) U ∧
      U ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖imaginaryStep H τ ψ - act U ψ‖ ≤
        2 * Real.sqrt 2 * Real.exp (-v / (2 * C)) := by
  let e := splitSites (neighborhood p S v)
  have ho := outside_bound hψ hc hs hH ht (subset_neighborhood p S hv) hv (outside_gap p S v)
  obtain ⟨U,hl,hu,he⟩ := RegisterAlignment.align e
    (norm_imaginaryStep_eq_one (H := H) (Δτ := τ) hψ) hψ
  refine ⟨U,hl,hu,le_of_sq_le_sq ?_ (by positivity)⟩
  refine (he.trans ho).trans ?_
  have hexp : Real.exp 2 ≤ 8 :=
    le_of_mul_le_mul_right (penalty hH ht hψ).2.le (weight_pos H τ hψ)
  have heq : (2 * Real.sqrt 2 * Real.exp (-v / (2 * C))) ^ 2 =
      8 * Real.exp (-v / C) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq (Real.exp _), ← Real.exp_add,
      show -v / (2 * C) + -v / (2 * C) = -v / C by ring]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le

end Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
