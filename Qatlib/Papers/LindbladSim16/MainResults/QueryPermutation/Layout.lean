/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Permutation
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Layout

@[expose] public section

/-!
# Returning the system register to the end of the simulation layout
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (prefixBits suffix prefix_read suffix_read prefix_place suffix_place)

/-- Cast only the register length, preserving every bit position. -/
def shift (ha : n = N) : Reg n ↪ Reg N := by
  subst N
  exact Function.Embedding.refl _

theorem shift_place (ha : n = N) :
    Placement (finCongr ha).toEmbedding (shift ha) := by
  subst N
  exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

private theorem shift_apply (ha : n = N) (x : Reg n) (i : Fin n) (j : Fin N)
    (he : i.val = j.val) : shift ha x j = x i := by
  subst N
  obtain rfl := Fin.ext he
  rfl

private theorem concat (x : Reg n) (k c : ℕ) :
    shift (Nat.add_assoc n k c) (prefixBits (n+k) (fun _ => false)
      (prefixBits n (fun _ => false) x)) =
      prefixBits n (fun _ => false) x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [shift_apply _ _ ((j.castAdd k).castAdd c) (j.castAdd (k+c)) rfl]
    exact ((prefix_place (n+k) _).read _ (j.castAdd k)).trans
      (((prefix_place n _).read _ j).trans ((prefix_place n _).read _ j).symm)
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) j
    · rw [shift_apply _ _ ((Fin.natAdd n u).castAdd c) (Fin.natAdd n (u.castAdd c)) rfl]
      exact ((prefix_place (n+k) _).read _ (Fin.natAdd n u)).trans
        ((suffix_read _ (fun _ : Fin k => false) u).trans
          (suffix_read _ (fun _ : Fin (k+c) => false) (u.castAdd c)).symm)
    · rw [shift_apply _ _ (Fin.natAdd (n+k) u) _ (by simp [Nat.add_assoc])]
      exact (suffix_read _ (fun _ : Fin c => false) u).trans
        (suffix_read _ (fun _ : Fin (k+c) => false) (Fin.natAdd k u)).symm

/-- The extra clean register counts in the workspace size. -/
def workspace (n k : ℕ) := k+(2+n+k)

theorem flatten (d : I ↪ Reg n) (k : ℕ) :
    (code d k).trans (shift (Nat.add_assoc (2+n) k (2+n+k))) =
      Wires.pad d (workspace n k) := by
  ext x : 1
  exact concat (suffix n ![false,true] (d x)) k (2+n+k)

theorem system [Fintype I] [Fintype J] {d : I ↪ Reg b} {v : J ↪ Reg n}
    {U : Ω → Matrix (I × J) (I × J) ℂ}
    (h : Compiled Q (fun _ => code (pair d v) k) U g) :
    Compiled Q (fun _ => pair (Wires.pad d (workspace (b+n) k)) v) U g := by
  have hh := h.routed (P:=fun _ => shift (Nat.add_assoc (2+(b+n)) k (2+(b+n)+k)))
    (fun _ => shift_place _)
  simp only [flatten] at hh
  have hu := hh.routed (P:=fun _ => PhaseNoise.reorder b n (workspace (b+n) k))
    (fun _ => PhaseNoise.reorder_place _ _ _)
  simpa only [PhaseNoise.pad_pair] using hu

end Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation
