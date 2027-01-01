/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalPlan
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalOutput
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One device-independent simulation plan with gates, calls, flags and tolerance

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


/-- The compressed physical circuit on the original system. Its total wire count
is unchanged when the extra sector flag joins the discarded workspace. -/
theorem plan (o : Ω) (ht : 0 ≤ t) (he : 0 < ε) :
    let l := depth d (t*budget M) ε
    let Q := oracle v M l T
    let q := count d l
    let s := steps v l P o t
    let a := Truncation.allowance s (ε/2)
    let b := Refinement.depth a
    let h := Truncation.slots a
    let k := Detector.price m q b h
    let w := SparseProgram.workspace Q (n+1) m q b h k s
    ∃ gs : Relative.Plan Q (w+1+n), Relative.Legal gs ∧
      Relative.gates gs + Relative.calls gs ≤ price Q (n+1) m q b h k s ∧
      ∀ ω, Circuit.discard (Relative.output v (w+1) gs ω) = (simulation v P ω ht ε).map ∧
        finiteDiamondNorm (Circuit.discard (Relative.output v (w+1) gs ω) -
          (target P ω).flow t ht) ≤ ENNReal.ofReal ε := by
  intro l Q q s a b h k w
  let N := fun ω => Refinement.dyadic (lists v l P ω) ht (ε/2)
  have hh : Realized Q (wires v) w (fun ω => (N ω).map) (price Q (n+1) m q b h k s) :=
    (schedule v l P o ht (ε/2)).congr (fun ω => Rejection.simulation_eq _ ht _)
  obtain ⟨gs,hg,hb,hx⟩ := realize v N hh
  refine ⟨gs,hg,hb,fun ω => ⟨hx ω,?_⟩⟩
  rw [hx]
  exact accuracy v P ω ht he

/-- No per-operator side information is needed for the single total budget.
All m+1 operators can use the same mesh depth, with the stated m overhead. -/
theorem total (v : Fin D ≃ Reg n) (d m : ℕ) (hS : 0 < S) (ht : 0 ≤ t) (he : 0 < ε) :
    let M := SparseData.scale (m:=m) S
    let l := depth d (t*budget M) ε
    let Q := SparseData.device v m d S l
    let q := count d l
    let s := steps v l (single D m d hS) (SparseData.blank D m d hS) t
    let a := Truncation.allowance s (ε/2)
    let b := Refinement.depth a
    let h := Truncation.slots a
    let k := Detector.price m q b h
    let w := SparseProgram.workspace Q (n+1) m q b h k s
    ∃ gs : Relative.Plan Q (w+1+n), Relative.Legal gs ∧
      Relative.gates gs + Relative.calls gs ≤ price Q (n+1) m q b h k s ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (Relative.output v (w+1) gs ω) -
        ω.spec.flow t ht) ≤ ENNReal.ofReal ε := by
  intro M l Q q s a b h k w
  obtain ⟨gs,hg,hb,hx⟩ := plan v (single D m d hS) (SparseData.blank D m d hS) ht he
  exact ⟨gs,hg,hb,fun ω => (hx ω).2⟩

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
