/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Selection
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Padded

@[expose] public section

/-!
# A linear ordinary-gate upper bound for the separated Pauli tables
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SignLogic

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

open Qatlib.Papers.LindbladSim16.MainResults.Wires
open Qatlib.Papers.LindbladSim16.MainResults.Boolean

variable {A B : Signals I} {x y : I → ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

variable [Fintype W] [DecidableEq W]

/-- An explicit cost for a nonempty list with a prescribed active
wire set. There is no dependence on the simulated physical time. -/
theorem supported_program (s : Fin m → SignCube W) (S : Finset W)
    (hs : ∀ j, Supported S (s j)) (hm : 0 < m) (ht : 0 ≤ t) :
    let k := 2^S.card-1+m*2
    Realized (data W) (2+Native.space 1 m+k) ((input s).spec.flow t ht)
      (PhaseNoise.price (Native.space 1 m) (m*Native.denseCost 1) k) := by
  intro k
  let e := Native.many Native.digit m
  obtain ⟨p,hp,he⟩ := selected s S hs e coin_read
  have hu := ((coin m t ht).load Native.digit false (by decide)).repeated m
  exact dephase e hm ht (represents_parity s hm ht p he) hu hp

/-- Constant multiplier for the regime of at most twice as many
basis patterns on active data wires as there are table rows. -/
def linearPrice := 8+8*cellPrice+Native.denseCost 1

private theorem arithmetic (x y : ℕ) (hk : k ≤ 4*m) (hm : 0 < m) :
    (2+m+k)+(2*(x*k)+1+m*y) ≤ (8+8*x+y)*m := by
  have h := Nat.mul_le_mul_left x hk
  nlinarith only [h,hk,hm]

theorem linear (s : Fin m → SignCube W) (S : Finset W)
    (hs : ∀ j, Supported S (s j)) (hm : 0 < m) (ha : 2^S.card ≤ 2*m)
    (ht : 0 ≤ t) :
    ∃ w, 2 ≤ w ∧ w ≤ 7*m ∧ Realized (data W) w ((input s).spec.flow t ht) (linearPrice*m) := by
  have hx := supported_program s S hs hm ht
  dsimp only at hx
  rw [Native.space_eq,mul_one] at hx
  let k := 2^S.card-1+m*2
  have hk : k ≤ 4*m := by unfold k; omega
  refine ⟨2+m+k,by omega,by omega,Native.Realized.increase (data W) hx ?_⟩
  exact arithmetic cellPrice (Native.denseCost 1) hk hm

/-- The 2^n truth-table family has an exact ordinary-gate program
using O(2^n) gates and at most seven times that many clean work bits. -/
theorem tables (f : Table n) (ht : 0 ≤ t) :
    ∃ w, 2 ≤ w ∧ w ≤ 7*2^n ∧ Realized (data (Sites n)) w
      ((input (family f)).spec.flow t ht) (linearPrice*2^n) := by
  refine linear _ Finset.univ (fun _ i hi => (hi (Finset.mem_univ i)).elim)
    (by positivity) ?_ ht
  simp [Sites,pow_succ,mul_comm]

/-- Padding by the extra system wires of the polynomial-row
counterexample does not increase the upper bound. -/
theorem padded_tables (f : Table (2*n)) (ht : 0 ≤ t) :
    ∃ w, 2 ≤ w ∧ w ≤ 7*2^(2*n) ∧ Realized (data (Padded n)) w
      ((input (paddedFamily f)).spec.flow t ht) (linearPrice*2^(2*n)) := by
  let e : Sites (2*n) ↪ Padded n := ⟨Sum.inl,Sum.inl_injective⟩
  refine linear _ (Finset.univ.map e) ?_ (by positivity) ?_ ht
  · intro j i hi
    cases i with
    | inl u => exact (hi (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)).elim
    | inr u => rfl
  · simp [Sites,pow_succ,mul_comm]

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
