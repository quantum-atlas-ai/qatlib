/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Family

@[expose] public section

/-!
# Repeated physical sampler with a uniform query selector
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

variable {w p : ℕ} {L : Ω → Lists D m q} {o : Ω}
  {e : Record m q (2^b) h ↪ Reg w}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged)

/-- Realize the logical sampler model on all oracle inputs, with all
copies initialized to zero and the complete tape discarded at the end. -/
theorem Common.power (hc : Common L o t b h)
    (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*(L o).scale) ≤ Real.log 2)
    {y : Outputs m q (2^b) h} (hy : Ordered y)
    (he : Tagged e (initialJump m b h) (initialMarked m q b h))
    (hi : Compiles e (select (indicators (L o) t (uniform b) (start b))) u)
    (ho : Compiles e (jumps (L o) t (uniform b) (start b) h ⊗ₖ
      (1 : Matrix (Marked m q (2^b) h) _ ℂ)) p)
    (hg : Compiled Q (fun _ => pair e v.toEmbedding)
      (fun ω => select (fun x => word (term (L ω) t) (y x))) g) (s : ℕ) :
    Realized Q v (s*(w+1)) (fun ω => Rejection.segment (L ω) t b h ^ s)
      (s*(w+1)+s*Native.fullCost (2*u+p+g) 1) := by
  let M := fun ω => compressed ((L ω).rows t) (bypass m q) (2^b) h
  have hp (ω) : 0 < (M ω).weight :=
    Truncation.compressed_pos _ _ (identity_branch (L ω) t) (2^b) h
  have hh (ω) : (M ω).weight^1 ≤ 4 := Truncation.compressed_le _ _ h
    ((L ω).short_weight ht (2^b) (hc.short hs ω))
  have hu := Rejection.uniform_unitary b
  have hG := fun ω => Meters.word_unitary (L ω) t y
  have hB := Rejection.indicators_unitary (h:=h) (L o) ht hs hu (start b)
  have hP := Rejection.jumps_unitary (L o) ht hs hu (start b) h
  have hm := Relative.model_power M
    (G:=fun ω x => word (term (L ω) t) (y x))
    (B:=indicators (L o) t (uniform b) (start b))
    (P:=jumps (L o) t (uniform b) (start b) h)
    (i₀:=vacant (bypass m q).1 (2^b) h) (w:=vacant (bypass m q) (2^b) h)
    (hc.target ht hs hy) hG hB hP v he hi ho hg hp hh o hc.root s
  refine hm.congr fun ω => ?_
  rw [Rejection.physical (L ω) ht (hc.short hs ω) h]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
