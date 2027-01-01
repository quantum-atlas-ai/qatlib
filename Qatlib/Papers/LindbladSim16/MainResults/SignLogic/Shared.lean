/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Product

@[expose] public section

/-!
# Sharing every subset parity of the occupied data wires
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

variable [DecidableEq W] (d : I → Finset W)

/-- The sign of the occupancy parity of a subset of wires. -/
def parity (S : Finset W) (i : I) :=
  ∏ w ∈ S, bitSign (decide (w ∈ d i))

/-- Compute all subset parities together. Adding one data wire needs
one XOR with each previously available parity. -/
theorem shared (hc : Constants A) (S : Finset W)
    (hd : ∀ w ∈ S, (fun i => decide (w ∈ d i)) ∈ A) :
    ∃ B, Net A B (2^S.card-1) ∧
      ∀ T : Finset W, T ⊆ S → ∃ p ∈ B, ∀ i, bitSign (p i) = parity d T i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨A,by simp; exact Net.subset (Set.Subset.rfl),fun T hT => ?_⟩
    have he : T = ∅ := Finset.subset_empty.mp hT
    exact ⟨fun _ => false,hc false,by simp [parity,he,bitSign]⟩
  | @insert w S hw ih =>
    obtain ⟨B,hB,hp⟩ := ih (fun v hv => hd v (Finset.mem_insert_of_mem hv))
    choose p hm he using fun T : ↥S.powerset => hp T.val (Finset.mem_powerset.mp T.property)
    let q := fun i => decide (w ∈ d i)
    have hq : q ∈ A := hd w (Finset.mem_insert_self _ _)
    let f := fun T : ↥S.powerset => fun i => q i ^^ p T i
    have hn : Net (A ∪ B) (⋃ T, {f T}) (Fintype.card ↥S.powerset * 1) :=
      Net.all (fun T => {f T}) (fun T => Net.cell (.inl hq) (.inr (hm T)) Bool.xor)
    have hs : 2^S.card - 1 + Fintype.card ↥S.powerset * 1 = 2^(insert w S).card - 1 := by
      rw [Fintype.card_coe,Finset.card_powerset,Finset.card_insert_of_notMem hw,pow_succ]
      have : 0 < (2:ℕ)^S.card := by positivity
      omega
    rw [← hs]
    refine ⟨_,hB.chain hn.keep,fun T hT => ?_⟩
    by_cases hx : w ∈ T
    · have hu : T.erase w ⊆ S := by
        intro v hv
        obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hv
        exact (Finset.mem_insert.mp (hT hin)).resolve_left hne
      let a : ↥S.powerset := ⟨T.erase w,Finset.mem_powerset.mpr hu⟩
      refine ⟨f a,.inr (Set.mem_iUnion.mpr ⟨a,rfl⟩),fun i => ?_⟩
      have ho : parity d T i = bitSign (q i)*parity d a.val i :=
        (Finset.mul_prod_erase T (fun j => bitSign (decide (j ∈ d i))) hx).symm
      rw [ho,←he]
      unfold f
      cases q i <;> cases p a i <;> simp [bitSign]
    · have hu : T ⊆ S := fun v hv =>
        (Finset.mem_insert.mp (hT hv)).resolve_left (fun ha => hx (ha ▸ hv))
      obtain ⟨v,hv,h⟩ := hp T hu
      exact ⟨v,.inl (.inr hv),h⟩

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
