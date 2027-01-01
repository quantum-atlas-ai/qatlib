/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Estimate
public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Polynomial

@[expose] public section

/-!
# Uniform ordinary and query gate bound for the sparse simulation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Plan Legal gates calls output)

/-- The precision is shared across all admissible sparse devices.
The measured cost comes from the exact program used for the channel. -/
theorem simulate (v : Fin D ≃ Reg n) (m d : ℕ) (hS : 0 < S)
    (ht : 0 ≤ t) (he : 0 < ε) :
    let τ := t*S
    let l := precision n m τ ε
    let Q := device v m d S l
    ∃ (w : ℕ) (gs : Plan Q (w+n)), Legal gs ∧
      ((gates gs + calls gs:ℕ):ℝ) ≤ scale τ * ((polynomial.eval (radius n d m τ ε) : ℕ):ℝ) ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (output v w gs ω) - ω.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro τ l Q
  let q := count d n l
  let s := steps v m d l hS t
  let a := budget (horizon d n m τ) (ε/2)
  let b := depth a
  let h := slots a
  let k := Detector.price m q b h
  let δ := s*a
  have hs : 0 < s := segments_pos _ _
  have hu : 0 < δ ∧ δ ≤ ε/2 ∧ allowance s δ = a :=
    adjust hs (horizon_one _ _ _ _) (step_bound v m d l hS ht) (half_pos he)
  have hp := SparseProgram.schedule v m d l hS ht δ
  dsimp only at hp
  rw [hu.2.2] at hp
  obtain ⟨gs,hg,hc,ho⟩ := hp
  refine ⟨SparseProgram.workspace Q n m q b h k s,gs,hg,?_,fun ω => ?_⟩
  · rw [eval]
    exact (Nat.cast_le.mpr hc).trans (estimate v m d hS ht he)
  · rw [ho]
    have h₁ := Rejection.simulation_bound (lists v l hS ω) ht hu.1
    have h₂ := SparseData.perturbation v hS ω ht he
    have hv := Circuit.diamond_triangle _ _ _ hu.1.le (half_pos he).le h₁ h₂
    exact hv.trans (ENNReal.ofReal_le_ofReal (by linarith only [hu.2.1]))

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
