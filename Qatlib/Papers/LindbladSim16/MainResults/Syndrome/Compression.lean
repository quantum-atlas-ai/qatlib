/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Parity
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Condition

@[expose] public section

/-!
# Compressing equal-prefix Pauli signs to parity and one tail mask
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

/-- Encode a real sign as the Boolean convention of a Pauli mask. -/
def encode (x : ℝ) : Bool := decide (x = 1)

private theorem encode_ok {x : ℝ} (hx : |x| = 1) : boolSign (encode x) = x := by
  have hs : x^2 = 1 := by rw [←sq_abs,hx,one_pow]
  rcases sq_eq_one_iff.mp hs with he|he <;> norm_num [he,encode,boolSign]

variable [Fintype I]

/-- Parity of the switches in one block. -/
def oddSwitch (z : I → Bool) := !(encode (∏ i, applyBit (z i) (-1)))

theorem common (z : I → Bool) {x : ℝ} (hx : |x| = 1) :
    applyBit (oddSwitch z) x = ∏ i, applyBit (z i) x := by
  have hs : x^2 = 1 := by rw [←sq_abs,hx,one_pow]
  rcases sq_eq_one_iff.mp hs with he|he
  · simp [he,applyBit]
  · rw [he]
    have ha : |∏ i, applyBit (z i) (-1)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ => by cases h : z i <;> norm_num [applyBit]
    refine Eq.trans ?_ (encode_ok ha)
    unfold oddSwitch
    cases encode (∏ i, applyBit (z i) (-1)) <;> simp [boolSign,applyBit]

/-- The Pauli string obtained by multiplying the indicated masks. -/
def merge (s : I → SignCube R) (z : I → Bool) : SignCube R :=
  fun r => encode (∏ i, applyBit (z i) (boolSign (s i r)))

theorem merge_bit (s : I → SignCube R) (z : I → Bool) (r : R) :
    boolSign (merge s z r) = ∏ i, applyBit (z i) (boolSign (s i r)) := by
  apply encode_ok
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by
    cases h : z i <;> cases he : s i r <;> norm_num [applyBit,boolSign]

theorem merge_character (s : I → SignCube R) (z : I → Bool) (x : Finset R) :
    character x (merge s z) = ∏ i, applyBit (z i) (character x (s i)) := by
  simp only [character,merge_bit]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => by cases h : z i <;> simp [applyBit]

/-- A product of independently drawn masks can itself be prepared
on a single mask register. -/
def power [Fintype R] [DecidableEq R] (μ : Law (SignCube R)) (k : ℕ) :=
  (Law.bundle (fun _ : Fin k => μ)).observe (fun x => merge x (fun _ => true))

/-- A real character correlation of a random mask. -/
def moment [Fintype R] [DecidableEq R] (μ : Law (SignCube R)) (x y : Finset R) :=
  μ.mean (fun v => character x v * character y v)

theorem power_moment [Fintype R] [DecidableEq R] (μ : Law (SignCube R))
    (k : ℕ) (x y : Finset R) :
    moment (power μ k) x y = moment μ x y ^ k := by
  rw [moment,power,Law.observe_mean]
  simp only [merge_character,applyBit,ite_true,←Finset.prod_mul_distrib]
  rw [Law.bundle_mean _ (fun _ v => character x v * character y v)]
  simp [moment]

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
