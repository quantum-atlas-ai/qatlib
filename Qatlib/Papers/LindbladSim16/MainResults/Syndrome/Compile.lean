/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Machine
public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Mixed
public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Tables

@[expose] public section

/-!
# An explicit finite resource bound for exact grouped dephasing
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

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
open Qatlib.Papers.LindbladSim16.MainResults.Syndrome

variable {R S : Type} {p : ℕ}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

open Qatlib.Papers.LindbladSim16.MainResults.SignLogic

variable [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
  {s : Fin m → SignCube W} (L : Split s I S J R)

/-- Width of the independent sample registers. -/
def width (m b a : ℕ) := m+b*a

/-- All clean ancillas, including the intermediate logic outputs. -/
def work (p m b a : ℕ) := 2+width m b a+logic p m b a

/-- Total cost in ordinary one-qubit gates and CNOTs. -/
def cost (p m b a : ℕ) :=
  price (width m b a) (prep m b a) (logic p m b a)

/-- A single list implements the exact map on all inputs. Every
counter, controlled sign, preparation and uncomputation is charged. -/
theorem Split.compiled (T : Finset W) (hf : ∀ i, Supported T (L.front i))
    (hm : 0 < m) (ht : 0 ≤ t) (hp : Fintype.card I ≤ 2^p) (hr : 0 < Fintype.card R) :
    let b := Fintype.card (Slot J (p+1))
    Realized (data W) (work T.card (Fintype.card I) b (Fintype.card R))
      ((input s).spec.flow t ht) (cost T.card (Fintype.card I) b (Fintype.card R)) := by
  intro b
  let e := code I J R (p+1)
  obtain ⟨z,hz⟩ := loaded (I:=I) ((rows S m t ht).observe oddSwitch) (L.conditional ht) (p+1) hr
  obtain ⟨q,hq,he⟩ := mixed (Boolean.constants (pair e (data W).toEmbedding))
    Prod.snd L.front T hf L.wire L.key Prod.fst hp (data_bits e)
    (front_bit (data W).toEmbedding) (back_bit (data W).toEmbedding)
  have hd : Fintype.card I < 2^(p+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos p
    omega
  have hc : Represents (L.law ht (p+1)) q s t := by
    intro i j
    simp only [he]
    exact L.exact ht hm hd i j
  have hu := dephase e hm ht hc hz hq
  rw [Native.space_eq,Native.space_eq,mul_one] at hu
  exact hu

/-- The identical bound in the arbitrary two-body model, on the same
named data wires and with the same final partial trace. -/
theorem Split.program (T : Finset W) (hf : ∀ i, Supported T (L.front i))
    (hm : 0 < m) (ht : 0 ≤ t) (hp : Fintype.card I ≤ 2^p) (hr : 0 < Fintype.card R) :
    let b := Fintype.card (Slot J (p+1))
    let w := work T.card (Fintype.card I) b (Fintype.card R)
    ∃ g ≤ cost T.card (Fintype.card I) b (Fintype.card R),
      ∃ u : Program W (Fin w) g, (realize u).map = (input s).spec.flow t ht := by
  intro b w
  have hw : 2 ≤ w := by unfold w work; omega
  exact NamedGates.count hw (L.compiled T hf hm ht hp hr)

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
