/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Parity

@[expose] public section

/-!
# Reconstructing grouped powers from binary count digits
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

/-- Reconstruct an integer power from the binary digits of its
exponent. No positivity assumption on the base is needed. -/
theorem digits (x : ℝ) {k : ℕ} (hk : k < 2^d) :
    (∏ j : Fin d, applyBit (k.testBit j.val) (x^(2^j.val:ℕ))) = x^k := by
  induction d generalizing k x with
  | zero =>
    rw [pow_zero] at hk
    simp [show k=0 by omega]
  | succ d ih =>
    rw [pow_succ] at hk
    rw [Fin.prod_univ_succ]
    have ha : k/2 < 2^d := by omega
    have he (i : Fin d) :
        applyBit (k.testBit i.succ.val) (x^(2^i.succ.val:ℕ)) =
          applyBit ((k/2).testBit i.val) ((x^2)^(2^i.val:ℕ)) := by
      rw [Fin.val_succ,Nat.testBit_succ,pow_succ',pow_mul]
    simp only [he]
    rw [ih _ ha,←pow_mul]
    have ho : applyBit (k.testBit (0 : Fin (d+1)).val) (x^(2^(0 : Fin (d+1)).val:ℕ)) =
        x^(k%2) := by
      by_cases h : k%2=1
      · simp [applyBit,h]
      · simp [applyBit,show k%2=0 by omega]
    rw [ho,←pow_add,Nat.mod_add_div]

variable [Fintype I] [DecidableEq J]

/-- Group addresses by a known label and the observed parity bit. -/
def count (f : I → J) (b : I → Bool) (r : J × Bool) :=
  (Finset.univ.filter (fun i => (f i,b i) = r)).card

theorem count_le (f : I → J) (b : I → Bool) (r : J × Bool) :
    count f b r ≤ Fintype.card I :=
  Finset.card_le_univ _

/-- One independent mask is allocated per group and count bit. -/
abbrev Slot (J : Type) (d : ℕ) := (J × Bool) × Fin d

def active (f : I → J) (b : I → Bool) (r : Slot J d) :=
  (count f b r.1).testBit r.2.val

theorem grouped [Fintype J] (f : I → J) (b : I → Bool)
    (M : J × Bool → ℝ) (h : Fintype.card I < 2^d) :
    (∏ r : Slot J d, applyBit (active f b r) (M r.1^(2^r.2.val:ℕ))) =
      ∏ i, M (f i,b i) := by
  rw [Fintype.prod_prod_type,← Finset.prod_fiberwise' Finset.univ (fun i => (f i,b i)) M]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Finset.prod_const]
  exact digits (M r) (lt_of_le_of_lt (count_le f b r) h)

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
