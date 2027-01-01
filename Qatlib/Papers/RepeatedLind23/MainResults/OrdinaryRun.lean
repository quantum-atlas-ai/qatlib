/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryLayouts
public import Qatlib.Papers.RepeatedLind23.MainResults.DirectFixed

@[expose] public section

/-!
# Exact ordinary counts and both implementations at the prescribed error

Preparation and selection are counted by their instruction tags. The
three routing and correction gates at every call are charged separately
from the two ordinary preparation directions.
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

variable {n : ℕ} {t ε : ℝ}

/-- Number of calls to the two ordinary oracles, including adjoints. -/
def requests (n : ℕ) (b : ∀ i, SequenceAt D L (K i)) :=
  charge n (fun i => (costs (b i)).1 + (costs (b i)).2.1)

/-- All calls and fixed matrix gates in the ordinary words. Bath preparations
are counted separately by the logical run certificate. -/
def operations (n : ℕ) (b : ∀ i, SequenceAt D L (K i)) :=
  charge n (fun i => (costs (b i)).1 + (costs (b i)).2.1 + (costs (b i)).2.2)

/-- The ordinary query charge is no larger than the original combined work.
Including all the new fixed gates increases the work by at most a factor two. -/
theorem charge_bounds {a : Terms D L} {v : ∀ i, Terms D (K i)} {ω : Fin m → ℝ}
    {d : Fin m → ℕ} {w : ∀ i, Word D L (K i)} {b : ∀ i, SequenceAt D L (K i)}
    (hr : ∀ i, Replaces m a (v i) (ω i) (t/n) (d i) (w i) (b i)) :
    requests n b ≤ work n w ∧ operations n b ≤ 2 * work n w := by
  rw [requests,operations,work,charge_eq,charge_eq,charge_eq,
    ← Nat.mul_assoc 2 n,Nat.mul_comm 2 n,Nat.mul_assoc]
  constructor
  · refine Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)
    intro i _
    obtain ⟨he,hg⟩ := (hr i).2.2.2.2
    rw [he]
    dsimp only
    omega
  · refine Nat.mul_le_mul_left _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    obtain ⟨he,hg⟩ := (hr i).2.2.2.2
    rw [he]
    dsimp only
    omega

/-- An ordinary run with explicit words, exact charges, both physical
layouts and the original bath preparation certificate. -/
def Certified (G : GKSL D) (a : Terms D L) (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) (d : Fin m → ℕ) (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ) :=
  (∀ i, Legal (b i)) ∧
    (∀ i, localGate m a (v i) (ω i) (t/n) (b i) ∈ Matrix.unitaryGroup _ ℂ) ∧
    (∀ i, costs (b i) = if coefficientMass (weight m a (v i) (ω i) (t/n)) = 0 then
      (0,0,0) else (12*d i,6*d i,28*d i + 1)) ∧
    Both G a v ω n t ε b u ∧
    ∃ w, Runs G a v p ω n t ε d w u ∧
      ∀ i, Replaces m a (v i) (ω i) (t/n) (d i) (w i) (b i)

/-- Every certified direct simulation admits ordinary oracle words preserving
the entire output, the bath charge and the per-pulse order. -/
theorem from_run {G : GKSL D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {p ω : Fin m → ℝ}
    {d : Fin m → ℕ} {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ}
    (h : Runs G a v p ω n t ε d w u) :
    ∃ b : ∀ i, SequenceAt D L (K i), Certified G a v p ω n t ε d b u ∧
      requests n b ≤ work n w ∧ operations n b ≤ 2 * work n w := by
  choose b hb using fun i => replacement (h.1 i)
  have hh := h
  obtain ⟨_,_,_,hq,hg,_,_,_,hl⟩ := h
  refine ⟨b,⟨fun i => (hb i).2.1,fun i => replacement_unitary (hb i),?_,
    both hl hb,⟨w,hh,hb⟩⟩,charge_bounds hb⟩
  · intro i
    rw [(hb i).2.2.2.2.1,hq,hg,selects,fixed]
    split
    · rfl
    · exact Prod.ext (by dsimp only; omega) (Prod.ext rfl (by dsimp only; omega))

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
