/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalMux
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalStatic
public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Implementing the doubled-register power with a single plan on the original oracle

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
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled Device Realized)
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


/-- One row uses both preparations and all h high-level selectors. -/
def rowPrice (Q : Device Ω) (n m q b h k : ℕ) :=
  2*Meters.rejectCost m q h k (Proposal.innerCost m q b h) +
    Meters.rejectCost m q h k (Proposal.jumpCost m b h) +
    h*selection Q (Meters.bits m q b h k) n m q

/-- Total gate and call ceiling, including initialization, amplification and s segments. -/
def price (Q : Device Ω) (n m q b h k s : ℕ) :=
  SparseProgram.workspace Q n m q b h k s + s*Native.fullCost (rowPrice Q n m q b h k) 1

/-- One and the same physical circuit is used even on tables with different nonzero counts. -/
theorem repeated (o : Ω) (ht : 0 ≤ t)
    (hs : ((2^b:ℕ):ℝ)*(t*(lists v l P o).scale) ≤ Real.log 2)
    (hc : Meters.Computes m (count d l) b h k) (s : ℕ) :
    let Q := oracle v M l T
    let q := count d l
    Realized Q (wires v) (SparseProgram.workspace Q (n+1) m q b h k s)
      (fun ω => Rejection.segment (lists v l P ω) t b h ^ s)
      (price Q (n+1) m q b h k s) := by
  intro Q q
  obtain ⟨y,hy,hn⟩ := hc
  obtain ⟨f,he,hi,ho⟩ := SparseProgram.preparation (lists v l P o) ht hs hn
  let w := SparseProgram.scratch Q (n+1) m q b h k
  have hg := chronological v l P o t f y
  exact (common v l P o t b h).power ht hs hy (SparseProgram.retain he w)
    (Wires.pad_code hi w) (Wires.pad_code ho w) hg s

/-- The number of segments is independent of all unknown positions and signs. -/
def steps (o : Ω) (t : ℝ) := Circuit.segments (lists v l P o).scale t

/-- The actual sampler and the abstract finite dyadic schedule have the same data map. -/
theorem schedule (o : Ω) (ht : 0 ≤ t) (ε : ℝ) :
    let Q := oracle v M l T
    let q := count d l
    let s := steps v l P o t
    let a := Truncation.allowance s ε
    let b := Refinement.depth a
    let h := Truncation.slots a
    let k := Detector.price m q b h
    Realized Q (wires v) (SparseProgram.workspace Q (n+1) m q b h k s)
      (fun ω => Rejection.simulation (lists v l P ω) t ε)
      (price Q (n+1) m q b h k s) := by
  intro Q q s a b h k
  let L := lists v l P o
  have hs := Circuit.short_interval t L.scale (Circuit.segments_pos _ _)
    (Refinement.grid_pos a) (Circuit.segments_le _ _)
  have he := repeated v l P o (Circuit.interval_nonneg ht s (Refinement.grid a)) hs
    (Detector.computes m q b h) s
  refine he.congr fun ω => ?_
  rw [Rejection.simulation,common_mass v l P ω o]
  rfl

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
