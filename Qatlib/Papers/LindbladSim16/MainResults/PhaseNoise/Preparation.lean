/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Diagonal
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Tensor

@[expose] public section

/-!
# Ordinary-gate charges for sampling finite laws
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

namespace Law

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A finite law is sampled from a fixed seed by an actual elementary
circuit on the given register, including its unused code states. -/
def Prepared (μ : Law I) (e : I ↪ Reg b) (z : I) (g : ℕ) : Prop :=
  ∃ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup _ ℂ ∧ Compiles e U g ∧
    ∀ i, ‖U i z‖^2 = μ.mass i

/-- A dense synthesis cost for a small finite probability table. -/
theorem load (μ : Law I) (e : I ↪ Reg b) (z : I) (hb : 0 < b) :
    Prepared μ e z (Native.denseCost b) := by
  let x := fun i => Real.sqrt (μ.mass i)
  have hx : ∀ i, 0 ≤ x i := fun i => Real.sqrt_nonneg _
  have hs : ∑ i, x i^2 = 1 := by
    simp only [x,Real.sq_sqrt (μ.nonneg _),μ.normalized]
  have hu := nonnegativePrepare_unitary x z hx hs
  refine ⟨_,hu,Native.dense e hb hu,fun i => ?_⟩
  rw [nonnegativePrepare_column _ _ hx,Complex.norm_of_nonneg (hx i)]
  exact Real.sq_sqrt (μ.nonneg _)

variable {μ : Law I} {ν : Law J} {e : I ↪ Reg b} {f : J ↪ Reg a}
  {z : I} {w : J}

theorem Prepared.pair (hx : Prepared μ e z g) (hy : Prepared ν f w k) :
    Prepared (μ.pair ν) (Native.pair e f) (z,w) (g+k) := by
  obtain ⟨U,hu,hs,hm⟩ := hx
  obtain ⟨V,hv,hr,hn⟩ := hy
  refine ⟨_,Matrix.kronecker_mem_unitary hu hv,hs.tensor hr,fun i => ?_⟩
  change ‖U i.1 z * V i.2 w‖^2 = _
  simp only [norm_mul,mul_pow,hm,hn,Law.pair]

/-- Repeating a one-register preparation on independent fresh bits. -/
theorem Prepared.repeated (hx : Prepared μ e z g) (m : ℕ) :
    Prepared (bundle (fun _ : Fin m => μ)) (Native.many e m)
      (fun _ => z) (m*g) := by
  obtain ⟨U,hu,hs,hm⟩ := hx
  refine ⟨_,Rejection.slots_unitary _ (fun _ => hu),
    Rejection.repeat_compile hs m,fun i => ?_⟩
  simp only [Rejection.slots,norm_prod,←Finset.prod_pow,hm,bundle]

end Law

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
