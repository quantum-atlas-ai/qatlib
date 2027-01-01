/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Compression

@[expose] public section

/-!
# Exact correlations after conditioning on one block parity
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Syndrome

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

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

variable {R S : Type} {p d : ℕ}

variable [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

/-- The Pauli mask produced in a block conditional on its parity. -/
def tail (μ : Law (I → Bool)) (s : I → SignCube R) (b : Bool) :=
  (μ.given oddSwitch b).observe (merge s)

/-- Summing over the parity of a block and then over its tail mask
is the same as sampling every row of that block. -/
theorem condition (μ : Law (I → Bool)) (s : I → SignCube R)
    (x y : Finset R) {a : ℝ} (ha : |a| = 1) :
    (μ.observe oddSwitch).mean
      (fun b => applyBit b a * moment (tail μ s b) x y) =
      μ.mean (fun z => ∏ i, applyBit (z i)
        (a * (character x (s i) * character y (s i)))) := by
  let f := fun b z => applyBit b a * (character x (merge s z) * character y (merge s z))
  refine Eq.trans ?_ ((μ.total oddSwitch f).trans ?_)
  · exact Law.mean_congr _ fun b => by rw [moment,tail,Law.observe_mean,Law.scale]
  · apply Law.mean_congr
    intro z
    dsimp only [f]
    rw [common z ha,merge_character,merge_character]
    simp only [←Finset.prod_mul_distrib,applyBit_mul]

/-- Conditional tail correlation for the actual Bernoulli coins.
The common prefix factor may depend on both matrix-unit indices. -/
theorem block (s : I → SignCube R) (x y : Finset R)
    {a : ℝ} (ha : |a| = 1) (m : ℕ) (ht : 0 ≤ t) :
    let μ := Law.bundle (fun _ : I => coin m t ht)
    (μ.observe oddSwitch).mean (fun b => applyBit b a * moment (tail μ s b) x y) =
      ∏ i, Real.exp ((t/m) * (a * (character x (s i) * character y (s i))-1)) := by
  intro μ
  rw [condition μ s x y ha]
  unfold μ
  rw [Law.bundle_mean _
    (fun i v => applyBit v (a * (character x (s i) * character y (s i))))]
  refine Finset.prod_congr rfl fun i _ => mean_sign _ ?_
  rw [abs_mul,ha,one_mul,abs_mul,character_abs,character_abs,one_mul]

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
