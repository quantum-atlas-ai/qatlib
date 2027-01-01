/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalScale
public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charging both factors of a quadratic jump and the coefficient phase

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


variable (ht : Test Ω e (wires v) p a)
include ht

/-- Every nonzero digit selection uses the same register width and the original query. -/
theorem single_load (i : Option (Fin m)) (x : Fin (count d l)) :
    Conditioned (oracle v M l T) (wires v) e p a (fun ω => (TwoSides.row v M l T i ω).gate x)
      (3*cost (oracle v M l T) b (n+1) a) := by
  rw [TwoSides.allowance_eq]
  exact TwoSides.load v M l T i ht x

/-- Every term has at most two loads, one of which can be reversed. -/
theorem product_load (i : Option (Fin m)) (x : Label m (count d l)) :
    Conditioned (oracle v M l T) (wires v) e p a (fun ω => (lists v l P ω).gate i x)
      (6*cost (oracle v M l T) b (n+1) a) := by
  have hi := Conditioned.identity (oracle v M l T) (wires v) e p a
  have get := single_load (M:=M) (T:=T) v l ht
  rcases i with _|j <;> rcases x with _|z|⟨r,s,t⟩
  · exact hi.mono (Nat.zero_le _)
  · exact (get none z).mono (by omega)
  · exact ((get (some r) s).inverse.mul (get (some r) t)).mono (by omega)
  · exact hi.mono (Nat.zero_le _)
  · exact (get (some j) z).mono (by omega)
  · exact hi.mono (Nat.zero_le _)

/-- The phase gate is a function of public data and a single classical reference. -/
theorem letter (o : Ω) (t : ℝ) (x : Letter m (count d l)) :
    Conditioned (oracle v M l T) (wires v) e p a (fun ω => term (lists v l P ω) t x)
      (7*cost (oracle v M l T) b (n+1) a) := by
  let z := ((lists v l P o).rows t).coeff x.1 x.2
  have he (ω : Ω) : term (lists v l P ω) t x =
      coefficientPhase z • (lists v l P ω).gate x.1 x.2 := by
    rw [term,phaseAbsorbed,common_coeff v l P ω o t]
    rfl
  simp only [he]
  exact ((product_load v l P ht x.1 x.2).phased ht z).mono (by omega)

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
