/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Product
public import Qatlib.Papers.LindbladSim16.MainResults.ShortControl.Table
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Binary

@[expose] public section

/-!
# A fixed address code and ordinary gate list for both rate factors
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.ShortControl (clean cost)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (alphabet store)

/-- Bits in a single binary factor index. -/
def indexBits (m q : ℕ) := Nat.clog 2 (Fintype.card (Token m q))

/-- Original address, two factor addresses and all clean control work. -/
def entryBits (m q : ℕ) :=
  let w := indexBits m q
  Nat.clog 2 (Fintype.card (Record m q)) + space (2+w+w*2) 2

/-- Every label keeps its original address. All other fields are
static functions of that address, independent of the actual input table. -/
def code (m q : ℕ) : Record m q ↪ Reg (entryBits m q) :=
  store (alphabet _) (clean (alphabet _) (indexBits m q*2)) split

/-- Cost of two scans of the small table with all scratch restored. -/
def price (n m q : ℕ) := 2*(Fintype.card (Token m q) * cost n (indexBits m q))

/-- On unphased entries this is the original double-index matrix.
On phase-enabled entries its coefficient convention is justified
whenever the original coefficient is nonzero. -/
def op (L : Lists D m q) (t : ℝ) (x : Record m q) := word (run L t) (split x)

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)

include hp in
theorem entry (t : ℝ) :
    Compiles (pair (code m q) d.toEmbedding) (select (op L t)) (price n m q) :=
  Addressed.stored_selection (alphabet _) split
    (ShortControl.table (alphabet _) d (run L t) (products L t hp))

/-- The disabled phase flag gives every pair of row and term labels
an injective physical address, independently of the generator. -/
def raw (m q : ℕ) : Option (Fin m) × Label m q ↪ Reg (entryBits m q) :=
  (⟨fun x => (false,x),fun _ _ h => congrArg Prod.snd h⟩ :
    Option (Fin m) × Label m q ↪ Record m q).trans (code m q)

theorem raw_eq (x : Option (Fin m) × Label m q) :
    op L 0 (false,x) = L.gate x.1 x.2 :=
  product L 0 _ (by simp)

include hp in
/-- Every original gate in the common Euler alphabet, including
all m q² rate pairs and all zero-weight padding. -/
theorem all_labels :
    Compiles (pair (raw m q) d.toEmbedding)
      (select (fun x => L.gate x.1 x.2)) (price n m q) := by
  let f : Option (Fin m) × Label m q ↪ Record m q :=
    ⟨fun x => (false,x),fun _ _ h => congrArg Prod.snd h⟩
  have hh := Addressed.restrict (entry L d hp 0) f
  have he : (fun x => op L 0 (f x)) = (fun x => L.gate x.1 x.2) := funext (raw_eq L)
  rw [he] at hh
  exact hh

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
