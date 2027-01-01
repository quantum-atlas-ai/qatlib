/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Segment
public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Simulation

@[expose] public section

/-!
# Oracle simulation at the dyadic schedule with two halves of the tolerance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseProgram

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (jumps indicators uniform)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled Realized)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair Compiles)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (zeroLabel)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {h k r q u g : ℕ} {v : Fin D ≃ Reg n}
set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (compressed bypass identity_branch vacant)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (initialJump initialMarked term)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Outputs Ordered)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Record Jump Marked)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Rows)

variable {Ω : Type} {Q : Relative.Device Ω}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
  (segments interval short_interval interval_nonneg segments_pos segments_le)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.SparseData (precision simulation)

/-- The integer stage count comes entirely from known weights. -/
def steps (v : Fin D ≃ Reg n) (m d l : ℕ) (hS : 0 < S) (t : ℝ) :=
  segments (lists v l hS (blank D m d hS)).scale t

/-- One fixed legal program on all admissible sparse inputs.
There is a single initialization and terminal discard even when
the number of segments is larger than one. -/
theorem schedule (v : Fin D ≃ Reg n) (m d l : ℕ) (hS : 0 < S) (ht : 0 ≤ t) (ε : ℝ) :
    let Q := device v m d S l
    let q := count d n l
    let s := steps v m d l hS t
    let a := allowance s ε
    let b := depth a
    let h := slots a
    let k := Detector.price m q b h
    Realized Q v (workspace Q n m q b h k s)
      (fun ω => Rejection.simulation (lists v l hS ω) t ε)
      (cost Q n m q b h k s) := by
  intro Q q s a b h k
  let L := lists v l hS (blank D m d hS)
  have hs := short_interval t L.scale (segments_pos _ _) (Refinement.grid_pos a) (segments_le _ _)
  have hh := repeated v m d l hS (interval_nonneg ht s (grid a)) hs
    (Detector.computes m q b h) s
  refine hh.congr fun ω => ?_
  rw [Rejection.simulation,SparseData.scale_eq]
  rfl

/-- A computational-basis address reaches one padded row or
column slot. The total budget counts ordinary gates and each
full-width reversible position/value call. -/
theorem simulate (v : Fin D ≃ Reg n) (m d : ℕ) (hS : 0 < S)
    (ht : 0 ≤ t) (he : 0 < ε) :
    let l := precision n m (t*S) ε
    let Q := device v m d S l
    let q := count d n l
    let s := steps v m d l hS t
    let a := allowance s (ε/2)
    let b := depth a
    let h := slots a
    let k := Detector.price m q b h
    let w := workspace Q n m q b h k s
    ∃ gs : Relative.Plan Q (w+n), Relative.Legal gs ∧
      Relative.gates gs + Relative.calls gs ≤ cost Q n m q b h k s ∧
      ∀ ω, Circuit.discard (Relative.output v w gs ω) = simulation v hS t ε ω ∧
        finiteDiamondNorm (Circuit.discard (Relative.output v w gs ω) -
          ω.spec.flow t ht) ≤ ENNReal.ofReal ε := by
  intro l Q q s a b h k w
  obtain ⟨gs,hg,hc,ho⟩ := schedule v m d l hS ht (ε/2)
  refine ⟨gs,hg,hc,fun ω => ⟨ho ω,?_⟩⟩
  rw [ho]
  exact SparseData.accuracy v hS ω ht he

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
