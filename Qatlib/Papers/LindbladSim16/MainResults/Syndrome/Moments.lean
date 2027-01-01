/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Block
public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Digits

@[expose] public section

/-!
# Combining block moments through one law per active count digit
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

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- The independent digit tables are powers of the conditional mask
laws. The powering here describes finite nonuniform rotation angles. -/
def layers (ν : J × Bool → Law (SignCube R)) (d : ℕ) :=
  Law.bundle (fun r : Slot J d => power (ν r.1) (2^r.2.val))

/-- Accumulated tail factor on one data basis vector. -/
def factor (f : I → J) (b : I → Bool) (u : Slot J d → SignCube R) (x : Finset R) :=
  ∏ r, applyBit (active f b r) (character x (u r))

private theorem activated (ν : Law (SignCube R)) (b : Bool) (x y : Finset R) :
    ν.mean (fun u => applyBit b (character x u * character y u)) =
      applyBit b (moment ν x y) := by
  cases b
  · exact ν.mean_one
  · rfl

omit [DecidableEq I] in
theorem layers_mean (ν : J × Bool → Law (SignCube R)) (f : I → J)
    (b : I → Bool) (x y : Finset R) (hd : Fintype.card I < 2^d) :
    (layers ν d).mean (fun u => factor f b u x * factor f b u y) =
      ∏ i, moment (ν (f i,b i)) x y := by
  simp only [factor,←Finset.prod_mul_distrib,applyBit_mul,layers]
  rw [Law.bundle_mean _ (fun r u => applyBit (active f b r) (character x u * character y u))]
  simp only [activated,power_moment]
  exact grouped f b (fun r => moment (ν r) x y) hd

/-- Prefix and independent tail samples. -/
abbrev Record (I J R : Type) (d : ℕ) :=
  (I → Bool) × (Slot J d → SignCube R)

def draw (μ : Law Bool) (ν : J × Bool → Law (SignCube R)) (d : ℕ) : Law (Record I J R d) :=
  (Law.bundle (fun _ : I => μ)).pair (layers ν d)

/-- One joint sign of the sampled Pauli. -/
def total (f : I → J) (z : Record I J R d) (a : I → ℝ) (x : Finset R) :=
  (∏ i, applyBit (z.1 i) (a i)) * factor f z.1 z.2 x

theorem draw_mean (μ : Law Bool) (ν : J × Bool → Law (SignCube R))
    (f : I → J) (a c : I → ℝ) (x y : Finset R) (hd : Fintype.card I < 2^d) :
    (draw μ ν d).mean (fun z => total f z a x * total f z c y) =
      ∏ i, μ.mean (fun b => applyBit b (a i * c i) * moment (ν (f i,b)) x y) := by
  rw [draw,Law.pair_mean,←Law.bundle_mean (fun _ : I => μ)
    (fun i b => applyBit b (a i * c i) * moment (ν (f i,b)) x y)]
  apply Law.mean_congr
  intro b
  rw [Finset.prod_mul_distrib,←layers_mean ν f b x y hd,Law.scale]
  refine Law.mean_congr _ fun z => ?_
  dsimp only [total]
  rw [mul_mul_mul_comm]
  simp only [←Finset.prod_mul_distrib,applyBit_mul]

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
