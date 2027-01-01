/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Reorder

@[expose] public section

/-!
# Match the padded Boolean computation to the physical data layout
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires

private def concat (x : Reg n) (y : Reg m) := (regAppendEquiv n m).symm (x,y)

private theorem first (x : Reg n) (y : Reg m) (i : Fin n) :
    concat x y (i.castAdd m) = x i := prefix_read _ _ _

private theorem second (x : Reg n) (y : Reg m) (i : Fin m) :
    concat x y (Fin.natAdd n i) = y i := suffix_read _ _ _

private theorem wires (x : Reg 2) (y : Reg b) (z : Reg n) (u : Reg k) :
    reorder b n k (concat (concat x (concat y z)) u) =
      concat (concat (concat x y) u) z := by
  funext j
  obtain ⟨i,rfl⟩ := (positions b n k).surjective j
  change reorder b n k _ (wire b n k i) = concat (concat (concat x y) u) z (wire b n k i)
  rw [(reorder_place b n k).read]
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [first]
    refine Fin.addCases (fun p => ?_) (fun p => ?_) l
    · have he : wire b n k ((p.castAdd (b+n)).castAdd k) =
          (((p.castAdd b).castAdd k).castAdd n) := by
        apply Fin.ext
        simp only [wire,Function.Embedding.coeFn_mk,Fin.val_castAdd]
        split_ifs <;> omega
      rw [he,first,first,first,first]
    · rw [second]
      refine Fin.addCases (fun q => ?_) (fun q => ?_) p
      · have he : wire b n k ((Fin.natAdd 2 (q.castAdd n)).castAdd k) =
            (((Fin.natAdd 2 q).castAdd k).castAdd n) := by
          apply Fin.ext
          simp only [wire,Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_natAdd]
          split_ifs <;> omega
        rw [he,first,first,first,second]
      · have he : wire b n k ((Fin.natAdd 2 (Fin.natAdd b q)).castAdd k) =
            Fin.natAdd (2+b+k) q := by
          apply Fin.ext
          simp only [wire,Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_natAdd]
          split_ifs <;> omega
        rw [he,second,second]
  · have he : wire b n k (Fin.natAdd (2+(b+n)) l) =
        (Fin.natAdd (2+b) l).castAdd n := by
      apply Fin.ext
      simp only [wire,Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_natAdd]
      split_ifs <;> omega
    rw [he,second,first,second]

theorem pad_pair (e : I ↪ Reg b) (f : J ↪ Reg n) (k : ℕ) :
    (pad (pair e f) k).trans (reorder b n k) = pair (pad e k) f := by
  ext x : 1
  exact wires ![false,true] (e x.1) (f x.2) (fun _ : Fin k => false)

theorem padded [Fintype I] [Fintype J] {e : I ↪ Reg b} {f : J ↪ Reg n}
    {U : Matrix (I × J) (I × J) ℂ} (hc : Compiles (pad (pair e f) k) U g) :
    Compiles (pair (pad e k) f) U g := by
  rw [←pad_pair]
  exact Wires.place hc (reorder_place b n k)

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
