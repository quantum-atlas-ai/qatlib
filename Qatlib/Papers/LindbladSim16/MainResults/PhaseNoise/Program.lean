/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Exact
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Preparation
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Layout

@[expose] public section

/-!
# Physical realization of a sign law by an elementary circuit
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

open Qatlib.Papers.LindbladSim16.MainResults.Wires

variable [Fintype I] [DecidableEq I] (e : I ↪ Reg b) (d : Fin D ≃ Reg n)
  {U : Matrix I I ℂ} (p : I × Fin D → Bool)

/-- Total charge includes the cost of the initial code, every
Boolean cell, the phase gate, uncomputation and sample preparation. -/
def price (b g k : ℕ) := (2+b+k)+(2*(cellPrice*k)+1+g)

theorem compile (hu : Compiles e U g)
    (hn : Has (source (pair e d.toEmbedding)) p k) :
    Compiles (pair (pad e k) d.toEmbedding) (phaseGate U p) (2*(cellPrice*k)+1+g) := by
  obtain ⟨f,hf,h⟩ := Net.execute hn
  have hs : Compiles (pad (pair e d.toEmbedding) k) (Native.mark p) (2*(cellPrice*k)+1) :=
    hf.around (h p rfl).sign_gate
  exact (padded hs).mul ((pad_code hu k).left d.toEmbedding)

theorem physical (hu : Compiles e U g)
    (hn : Has (source (pair e d.toEmbedding)) p k) (z : I) :
    Realized d (2+b+k) (Completion.raw (phaseGate U p) z) (price b g k) :=
  Native.realize_code d (pad e k) (compile e d p hu hn) z

variable [Fintype W]

/-- All unknown input states, including entanglement with any finite
reference, are covered by one exact channel identity. -/
theorem dephase {d : Fin (dim W) ≃ Reg n} {μ : Law I} {z : I}
    {s : Fin m → SignCube W} {p : I × Fin (dim W) → Bool}
    (hm : 0 < m) (ht : 0 ≤ t) (hc : Represents μ p s t) (hu : μ.Prepared e z g)
    (hn : Has (source (pair e d.toEmbedding)) p k) :
    Realized d (2+b+k) ((input s).spec.flow t ht) (price b g k) := by
  obtain ⟨U,_,hp,h⟩ := hu
  rw [←realize_law U z μ p s hm ht hc h]
  exact physical e d p hp hn z

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
