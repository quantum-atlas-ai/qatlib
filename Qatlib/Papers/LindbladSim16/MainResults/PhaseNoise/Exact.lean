/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Diagonal
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Parity

@[expose] public section

/-!
# Exact dephasing from the correlations of one sign program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

variable [Fintype I] [Fintype W]

/-- Equality of all unconditioned sign correlations for the target
generator at time t. -/
def Represents (μ : Law I) (p : I × Fin (dim W) → Bool)
    (s : Fin m → SignCube W) (t : ℝ) : Prop :=
  ∀ i j, μ.mean (fun a => bitSign (p (a,i))*bitSign (p (a,j))) =
    Real.exp (t*(average s i j-1))

theorem same_map (F G : Module.End ℂ (Operator D))
    (h : ∀ i j, F (single i j 1) = G (single i j 1)) : F = G := by
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (X i j) = X i j • single i j (1:ℂ) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,h]

variable [DecidableEq I]

theorem realize_law (U : Matrix I I ℂ) (z : I) (μ : Law I)
    (p : I × Fin (dim W) → Bool) (s : Fin m → SignCube W) (hm : 0 < m)
    (ht : 0 ≤ t) (hc : Represents μ p s t) (hu : ∀ a, ‖U a z‖^2 = μ.mass a) :
    Completion.raw (phaseGate U p) z = (input s).spec.flow t ht := by
  refine same_map _ _ fun i j => ?_
  rw [flow_unit s hm ht]
  ext x y
  rw [phase_read U p μ z hu,hc x y,Matrix.smul_apply,smul_eq_mul]
  by_cases hx : x=i
  · subst x
    by_cases hy : y=j
    · subst y
      rfl
    · simp [Ne.symm hy]
  · simp [Ne.symm hx]

/-- Independent Bernoulli draws are sufficient, with a single phase
equal to the product of the selected character values. -/
theorem represents_parity (s : Fin m → SignCube W) (hm : 0 < m) (ht : 0 ≤ t)
    (p : Reg m × Fin (dim W) → Bool)
    (hp : ∀ x, bitSign (p x) = signs s x.1 x.2) :
    Represents (Law.bundle (fun _ : Fin m => coin m t ht)) p s t := by
  intro i j
  simp only [hp]
  exact exact_mean s hm ht i j

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
