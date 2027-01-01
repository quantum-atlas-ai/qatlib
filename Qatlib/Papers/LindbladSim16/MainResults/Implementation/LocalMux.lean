/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit costs for coherent label and word selection

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

variable {M : Option (Fin m) → ℝ} {T : Family Ω D m d}
variable (v : Fin D ≃ Reg n) (l : ℕ) (P : Bound M T) (ω : Ω)
open Qatlib.Papers.LindbladSim16.MainResults.Implementation.TwoSides (wires count oracle)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled Device)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Test layout cost)
open Qatlib.Papers.LindbladSim16.MainResults.QuerySelector (Conditioned)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Letter)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (term)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {p : I → Bool}
set_option synthInstance.maxSize 4096


/-- The fixed label scan also pays for the tests that miss their requested label. -/
def selection (Q : Device Ω) (b n m q : ℕ) :=
  Fintype.card (Letter m q) * (7*cost Q b n (Meters.size m q*2))

/-- A single multiplexed Euler term, including the two possible loads and the final phase. -/
theorem multiplex (o : Ω) (t : ℝ) {y : I → Letter m (count d l)}
    (hr : Proposal.Reads e (Meters.letter _ _) y) :
    let Q := oracle v M l T
    let q := count d l
    Compiled Q (fun _ => pair (layout Q e (n+1) (Meters.size m q*2)) (wires v).toEmbedding)
      (fun ω => select (fun i => term (lists v l P ω) t (y i))) (selection Q b (n+1) m q) := by
  intro Q q
  refine QuerySelector.collect y (fun ω => term (lists v l P ω) t) ?_
  exact fun j => letter v l P (Test.equals _ (wires v) hr j) o t j

/-- Iterate the selectors in their time order, restoring the common scratch at each slot. -/
theorem chronological (o : Ω) (t : ℝ) (e : I ↪ Reg b)
    (y : I → Fin h → Letter m (count d l)) :
    let Q := oracle v M l T
    let q := count d l
    let w := Native.space (Meters.size m q) h
    let f := Wires.record e (fun x => Native.many (Meters.letter m q) h (y x))
    Compiled Q (fun _ => pair (layout Q f (n+1) (Meters.size m q*2)) (wires v).toEmbedding)
      (fun ω => select (fun i => Euler.word (term (lists v l P ω) t) (y i)))
      (h*selection Q (b+w) (n+1) m q) := by
  intro Q q w f
  refine QuerySelector.word_program (layout Q f (n+1) (Meters.size m q*2)) (wires v)
    y (fun ω => term (lists v l P ω) t) ?_
  exact fun i => multiplex v l P o t
    (QuerySelector.record_read e (Meters.letter m q) y i)

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
