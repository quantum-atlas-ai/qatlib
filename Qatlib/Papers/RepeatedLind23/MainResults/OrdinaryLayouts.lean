/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryPhysical

@[expose] public section

/-!
# Ordinary oracle words in both bath layouts

The local register includes a second copy of the physical label. In the
deferred layout each copy may be retained through the final partial trace,
although it is restored after each logical query.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.Direct
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.LCU

/-- Decidable equality on the combined local register. -/
scoped instance bothEq (l k : ℕ) : DecidableEq (Register (Labels l k)) :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × Labels l k × Fin 2))

/-- Local dimension including the clean routing label. -/
theorem local_size (L k : ℕ) :
    Fintype.card (Register (Labels L k)) = 16 * (L + 4*k + 1)^2 := by
  simp only [Register,Host,Labels,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,label_count]
  ring

/-- Full dimension if every label pair is retained until the end. -/
theorem full_size (L : ℕ) (K : Fin m → ℕ) (n : ℕ) :
    Fintype.card (VariableBath.Bank
      (VariableBath.locations (fun i => Register (Labels L (K i))) n)) =
        (∏ i, 16 * (L + 4*K i + 1)^2) ^ n := by
  rw [VariableBath.register_count (A := fun i => Register (Labels L (K i))) n]
  simp only [local_size]

/-- Both concrete layouts with the ordinary oracle program in every location. -/
def Both (G : GKSL D) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ) : Prop :=
  let U := fun i => localGate m a (v i) (ω i) (t/n) (b i)
  let B := fun i => Preparation.prepared (u i)
  let W := deferred (L := fun i => Labels L (K i)) U n
  let Y := inputs (L := fun i => Labels L (K i)) (fun i => origin L (K i)) B n
  let f := output (J := fun i => Labels L (K i))
    (fun i => U i * initial (I := Fin D × Fin 2) (origin L (K i))) B n
  let g := fun X : Operator D => (W * (X ⊗ₖ Y) * Wᴴ).traceRight
  W ∈ Matrix.unitaryGroup _ ℂ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ g = f ∧
    inducedOneNorm (fun X => lindbladSemigroup G t X - f X) ≤ ε ∧
    inducedOneNorm (fun X => lindbladSemigroup G t X - g X) ≤ ε

/-- The ordinary oracle implementation realizes both layouts without changing
either the preparation list or the error allowance. -/
theorem both {G : GKSL D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {ω : Fin m → ℝ}
    {n : ℕ} {t ε : ℝ} {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ}
    {b : ∀ i, SequenceAt D L (K i)} {d : Fin m → ℕ}
    (hw : Layouts G a v ω n t ε w u)
    (hr : ∀ i, Replaces m a (v i) (ω i) (t/n) (d i) (w i) (b i)) :
    Both G a v ω n t ε b u := by
  let B := fun i => Preparation.prepared (u i)
  let U := fun i => localGate m a (v i) (ω i) (t/n) (b i)
  obtain ⟨hW,hY,htr,hf⟩ := defer_all (L := fun i => Labels L (K i))
    U (fun i => replacement_unitary (hr i)) (fun i => origin L (K i))
    B (fun i => Preparation.prepared_density (u i)) n
  have he : inducedOneNorm (fun X => lindbladSemigroup G t X -
      output (J := fun i => Labels L (K i))
        (fun i => U i * initial (I := Fin D × Fin 2) (origin L (K i))) B n X) ≤ ε := by
    have hc (i : Fin m) : channel (U i * initial (I := Fin D × Fin 2) (origin L (K i))) (B i) =
        channel (columns m a (v i) (ω i) (t/n) (w i)) (B i) :=
      replacement_channel (hr i) _
    simp only [Signal.output,hc]
    exact hw.2.2.2.2.1
  refine ⟨hW,hY,htr,funext hf,he,?_⟩
  unfold U B at hf
  simp_rw [hf]
  exact he

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
