/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Exact

@[expose] public section

/-!
# Producing real signs by elementary Boolean circuits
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

/-- A real sign is available with at most k binary Boolean cells. -/
def Computes (A : Signals I) (x : I → ℝ) (k : ℕ) :=
  ∃ p, Has A p k ∧ ∀ i, bitSign (p i) = x i

theorem Computes.mono (hx : Computes A x a) (ha : a ≤ b) : Computes A x b := by
  obtain ⟨p,hp,he⟩ := hx
  exact ⟨p,hp.mono ha,he⟩

theorem Computes.eq (hx : Computes A x a) (he : ∀ i, x i = y i) : Computes A y a :=
  (funext he : x = y) ▸ hx

theorem from_signal {p : I → Bool} (hp : p ∈ A) :
    Computes A (fun i => bitSign (p i)) 0 := ⟨p,available hp,fun _ => rfl⟩

theorem one (hc : Constants A) : Computes A (fun _ => 1) 0 := from_signal (hc false)

theorem Computes.product (hx : Computes A x a) (hy : Computes A y b) :
    Computes A (fun i => x i * y i) (a+b+1) := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq,hf⟩ := hy
  refine ⟨_,hp.binary hq Bool.xor,fun i => ?_⟩
  dsimp only
  rw [←he,←hf]
  cases p i <;> cases q i <;> simp [bitSign]

theorem Computes.conditional {p : I → Bool} (hx : Computes A x a) (hp : p ∈ A) :
    Computes A (fun i => applyBit (p i) (x i)) (a+1) := by
  obtain ⟨q,hq,hf⟩ := hx
  refine ⟨_,hq.binary (available hp) Bool.and,fun i => ?_⟩
  dsimp only
  rw [←hf]
  cases p i <;> cases q i <;> simp [bitSign,applyBit]

theorem product (hc : Constants A) (S : Finset J) (f : J → I → ℝ)
    (hf : ∀ j ∈ S, Computes A (f j) k) :
    Computes A (fun i => ∏ j ∈ S, f j i) (S.card*(k+1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one hc
  | @insert j s hj ih =>
    have hp := hf j (Finset.mem_insert_self _ _)
    have hq := ih (fun u hu => hf u (Finset.mem_insert_of_mem hu))
    refine ((hp.product hq).mono
      (show k+s.card*(k+1)+1 ≤ (insert j s).card*(k+1) by
        rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
        omega)).eq ?_
    intro i
    rw [Finset.prod_insert hj]

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
