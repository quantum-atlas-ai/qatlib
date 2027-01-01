/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Tail
public import Qatlib.Papers.LindbladSim16.MainResults.Hamming.Groups

@[expose] public section

/-!
# Shared prefix parities and conditional tail phases in a single logic network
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

open Qatlib.Papers.LindbladSim16.MainResults.Syndrome

variable {R S P : Type} {p : ℕ}
  [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
/-- All prefix factors reuse the same family of precomputed parities. -/
theorem prefix_phase (hc : Constants A) (u : I → Fin (dim W)) (s : P → SignCube W)
    (T : Finset W) (hs : ∀ j, Supported T (s j)) (z : I → P → Bool)
    (hu : ∀ w, (fun i => decide (w ∈ (basis W).symm (u i))) ∈ A)
    (hz : ∀ j, (fun i => z i j) ∈ A) :
    Computes A (fun i => ∏ j, applyBit (z i j) (phase (s j) (u i)))
      (2^T.card-1+Fintype.card P*2) := by
  obtain ⟨B,hB,hp⟩ := characters hc (fun i => (basis W).symm (u i)) T (fun w _ => hu w)
  let f := fun j i => applyBit (z i j) (phase (s j) (u i))
  have hf (j : P) (_ : j ∈ Finset.univ) : Computes (A ∪ B) (f j) 1 := by
    obtain ⟨p,hp,he⟩ := hp _ (hs j)
    have h₀ : Computes (A ∪ B) (fun i => phase (s j) (u i)) 0 :=
      ⟨p,available (.inr hp),he⟩
    exact h₀.conditional (.inl (hz j))
  obtain ⟨q,hq,he⟩ := product (hc.mono Set.subset_union_left) Finset.univ f hf
  rw [Finset.card_univ] at hq
  exact ⟨q,hB.chain hq,he⟩

/-- Cost in binary cells, with front support size n, prefix count m,
tail slot count b, and tail width a. -/
def logic (n m b a : ℕ) :=
  (2^n-1+m*2)+(50*m+b*(a*3+2))+1

omit [DecidableEq R] [DecidableEq P] in
/-- Charge all counts once, all tail masks once, and combine them
with the prefix phase by a final XOR. -/
theorem mixed (hc : Constants A) (u : I → Fin (dim W)) (s : P → SignCube W)
    (T : Finset W) (hs : ∀ j, Supported T (s j)) (w : R → W) (f : P → J)
    (z : I → Record P J R (p+1)) (hp : Fintype.card P ≤ 2^p)
    (hu : ∀ w, (fun i => decide (w ∈ (basis W).symm (u i))) ∈ A)
    (hz : ∀ j, (fun i => (z i).1 j) ∈ A)
    (hv : ∀ j r, (fun i => (z i).2 j r) ∈ A) :
    Computes A (fun i => total f (z i) (fun j => phase (s j) (u i)) (occupied w (u i)))
      (logic T.card (Fintype.card P) (Fintype.card (Slot J (p+1))) (Fintype.card R)) := by
  have h₀ := prefix_phase hc u s T hs (fun i => (z i).1) hu hz
  obtain ⟨B,hB,hb⟩ := Hamming.groups hc f (fun i => (z i).1) hz hp
  obtain ⟨q,hq,he⟩ := masks (hc.mono (show A ⊆ A ∪ B from Set.subset_union_left))
    w u f (fun i => (z i).1) (fun i => (z i).2) (fun r => .inr (hb r))
    (fun r => .inl (hu (w r))) (fun j r => .inl (hv j r))
  have h₁ : Computes A
      (fun i => factor f (z i).1 (z i).2 (occupied w (u i)))
      (50*Fintype.card P+Fintype.card (Slot J (p+1))*(Fintype.card R*3+2)) :=
    ⟨q,hB.chain hq,he⟩
  exact h₀.product h₁

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
