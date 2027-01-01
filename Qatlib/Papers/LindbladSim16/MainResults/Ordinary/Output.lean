/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Empty

@[expose] public section

/-!
# Exact and approximate output guarantees for ordinary circuits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)

variable {D n m q b h k : ℕ}

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Native (Realized factor)

variable {s t τ ε : ℝ}

/-- An ordinary circuit of the given real budget over the designated
data wires with arbitrary finite clean workspace and a final discard. -/
def Achieves (L : Lists D m q) (d : Fin D ≃ Reg n) (t : ℝ) (ht : 0 ≤ t) (ε G : ℝ) :=
  ∃ (w : ℕ) (gs : List (ReflectionGate (w+n))), reflectionLegal gs ∧
    QueryCount (reflectionCompile gs) = 0 ∧
    (GateCount (reflectionCompile gs):ℝ) ≤ G ∧
    finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
      ENNReal.ofReal ε

variable {L : Lists D m q} {d : Fin D ≃ Reg n} {ht : 0 ≤ t} {G : ℝ}

theorem Achieves.mono {G' : ℝ} (h : Achieves L d t ht ε G) (hg : G ≤ G') :
    Achieves L d t ht ε G' := by
  obtain ⟨w,gs,hl,hq,hg',he⟩ := h
  exact ⟨w,gs,hl,hq,hg'.trans hg,he⟩

theorem achieves {g w : ℕ} {U : Module.End ℂ (Operator D)}
    (hc : Realized d w U g) (hg : (g:ℝ) ≤ G)
    (he : finiteDiamondNorm (U - L.spec.flow t ht) ≤ ENNReal.ofReal ε) :
    Achieves L d t ht ε G := by
  obtain ⟨gs,hl,hq,hg',hu⟩ := hc
  exact ⟨w,gs,hl,hq,(Nat.cast_le.mpr hg').trans hg,by rw [hu]; exact he⟩

theorem scale_factor (τ : ℝ) (he : 0 < ε) :
    length τ ε ≤ factor (scale τ) (accuracy ε) := by
  have hx := length_gt τ he
  have hp := zero_lt_one.trans hx
  exact (le_mul_of_one_le_left hp.le (time_ge τ)).trans
    (Native.factor_lower (time_pos τ).le hx)

theorem cost_nonneg (n m q : ℕ) (τ : ℝ) (he : 0 < ε) :
    0 ≤ (price n m q:ℝ)*factor (scale τ) (accuracy ε) :=
  mul_nonneg (Nat.cast_nonneg _) ((zero_lt_one.trans (length_gt _ he)).le.trans
    (scale_factor τ he))

theorem exact_dense (n m q : ℕ) (he : 0 < ε)
    (hd : (4:ℝ)^(n+n+n) ≤ length τ ε) :
    (Native.denseCost (n+n+n):ℝ) ≤ (price n m q:ℝ)*factor (scale τ) (accuracy ε) := by
  rw [Native.denseCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine mul_le_mul ?_ (hd.trans (scale_factor τ he)) (by positivity) (by positivity)
  exact Nat.cast_le.mpr ((show 768*(n+n+n+1)^3 = 768*(3*n+1)^3 by ring).trans_le
    (Nat.le_add_left _ _))

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
