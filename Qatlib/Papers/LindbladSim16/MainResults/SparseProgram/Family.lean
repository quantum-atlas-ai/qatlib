/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Static
public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Model

@[expose] public section

/-!
# Uniform physical models for a family of compressed samplers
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

/-- Distinguished grid time used by both preparations. -/
def start (b : ℕ) : Fin (2^b) := ⟨0,by positivity⟩

/-- One reference input determines the schedule, dilution,
jump preparation and indicator preparation. -/
structure Common (L : Ω → Lists D m q) (o : Ω) (t : ℝ) (b h : ℕ) : Prop where
  /-- The same time bound applies to every input. -/
  scale : ∀ ω, (L ω).scale = (L o).scale
  /-- Equality extends to zero-probability Euler labels. -/
  coeff : ∀ ω, ((L ω).rows t).coeff = ((L o).rows t).coeff
  /-- Every conditional load uses the same unitary. -/
  inner : ∀ ω, indicators (h:=h) (L ω) t (uniform b) (start b) =
    indicators (L o) t (uniform b) (start b)
  /-- The jump unitary is fixed as well. -/
  outer : ∀ ω, jumps (L ω) t (uniform b) (start b) h = jumps (L o) t (uniform b) (start b) h

theorem common (v : Fin D ≃ Reg n) (hS : 0 < S) (m d l : ℕ) (t : ℝ) (b h : ℕ) :
    Common (lists v l hS) (blank D m d hS) t b h :=
  ⟨SparseData.scale_eq v l hS,fun ω => SparseData.coefficients v l hS ω t,
    fun ω => inner v l hS ω t _ _ h,fun ω => outer v l hS ω t _ _ h⟩

variable {L : Ω → Lists D m q} {o : Ω} (hc : Common L o t b h)
include hc

theorem Common.root (ω : Ω) :
    (compressed ((L ω).rows t) (bypass m q) (2^b) h).root =
      (compressed ((L o).rows t) (bypass m q) (2^b) h).root := by
  simp only [Rows.root,Rows.weight,Rows.mass,compressed,Truncation.component,
    Truncation.scalar,hc.coeff ω]

theorem Common.short (hs : ((2^b:ℕ):ℝ)*(t*(L o).scale) ≤ Real.log 2) (ω : Ω) :
    ((2^b:ℕ):ℝ)*(t*(L ω).scale) ≤ Real.log 2 := by
  rw [hc.scale]
  exact hs

/-- The physical selector uses the computed ordering, and can
depend on the unknown input solely through its query instructions. -/
theorem Common.target (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*(L o).scale) ≤ Real.log 2)
    {y : Outputs m q (2^b) h} (hy : Ordered y) (ω : Ω) :
    Refinement.Target (fun x => word (term (L ω) t) (y x))
      (indicators (L o) t (uniform b) (start b)) (jumps (L o) t (uniform b) (start b) h)
      (initialJump m b h) (initialMarked m q b h) (L ω) t (2^b) h := by
  rw [←hc.inner ω,←hc.outer ω]
  have ho : ∀ i, Refinement.prob (uniform b) (start b) i = 1/((2^b:ℕ):ℝ) :=
    Rejection.uniform_prob
  exact Rejection.target (L ω) ht (hc.short hs ω) (Rejection.uniform_unitary b) ho
    (Meters.selects (L ω) t y hy)

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
