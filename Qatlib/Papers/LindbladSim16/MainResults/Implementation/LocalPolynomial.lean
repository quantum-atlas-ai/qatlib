/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalFinish
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform one-flag circuit and one polynomial charging every gate and call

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
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Realized Plan Legal gates calls output)
open Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
  (inflation horizon segment radius segmentCap)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary (scale)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
set_option synthInstance.maxSize 4096

/-- One legal plan for all instances. The time budget for the sampler can be
tightened without changing the requested precision of the physical oracle. -/
theorem simulate (o : Ω) (hd : 0 < d) (ht : 0 ≤ t) (he : 0 < ε) :
    let τ := t*budget M
    let r := radius (n+1) d (m+d+1) τ ε
    let Q := oracle v M (depth d τ ε) T
    ∃ (w : ℕ) (gs : Plan Q (w+n)), Legal gs ∧
      ((gates gs + calls gs:ℕ):ℝ) ≤ scale τ * (3*((SparseBudget.polynomial.eval r:ℕ):ℝ)) ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (output v w gs ω) -
        (target P ω).flow t ht) ≤ ENNReal.ofReal ε := by
  intro τ r Q
  let l := depth d τ ε
  let q := count d l
  let s := steps v l P o t
  let a := Ordinary.budget (horizon d (n+1) (m+d+1) τ) (ε/2)
  let b := Refinement.depth a
  let h := slots a
  let k := Detector.price m q b h
  let w := SparseProgram.workspace Q (n+1) m q b h k s
  let δ := s*a
  have hs : 0 < s := Circuit.segments_pos _ _
  have hu : 0 < δ ∧ δ ≤ ε/2 ∧ allowance s δ = a :=
    SparseBudget.adjust hs (SparseBudget.horizon_one _ _ _ _)
      (step_bound v l P o hd ht) (half_pos he)
  let N := fun ω => Refinement.dyadic (lists v l P ω) ht δ
  have hp := schedule v l P o ht δ
  dsimp only at hp
  rw [hu.2.2] at hp
  have hn : Realized Q (wires v) w (fun ω => (N ω).map) (price Q (n+1) m q b h k s) :=
    hp.congr (fun ω => Rejection.simulation_eq _ ht _)
  obtain ⟨gs,hg,hc,hx⟩ := realize v N hn
  refine ⟨w+1,gs,hg,(Nat.cast_le.mpr hc).trans (estimate v P o hd ht he),fun ω => ?_⟩
  rw [hx]
  let L := lists v l P ω
  have hz := (stable (N ω) (L.spec.channel t ht)).trans (Refinement.dyadic_bound L ht hu.1)
  have htgt : (decode (L.spec.channel t ht)).map = (rounded l P ω).flow t ht := by
    rw [show L.spec = extend (rounded l P ω) from semantics v l P ω,readout]
  rw [htgt] at hz
  have hh := Circuit.diamond_triangle _ _ _ hu.1.le (half_pos he).le hz (flow_error P ω ht he)
  exact hh.trans (ENNReal.ofReal_le_ofReal (by linarith only [hu.2.1]))

/-- Specialization to a single positive bound on Equation (12).
No data-dependent precision, slot ordering or circuit is needed. -/
theorem uniform (v : Fin D ≃ Reg n) (m : ℕ) (hd : 0 < d) (hS : 0 < S)
    (ht : 0 ≤ t) (he : 0 < ε) :
    let τ := t*(((m:ℝ)+1)*S)
    let r := radius (n+1) d (m+d+1) τ ε
    let Q := SparseData.device v m d S (depth d τ ε)
    ∃ (w : ℕ) (gs : Plan Q (w+n)), Legal gs ∧
      ((gates gs + calls gs:ℕ):ℝ) ≤ scale τ * (3*((SparseBudget.polynomial.eval r:ℕ):ℝ)) ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (output v w gs ω) - ω.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  rw [←single_scale m hS]
  exact simulate v (single D m d hS) (SparseData.blank D m d hS) hd ht he

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
