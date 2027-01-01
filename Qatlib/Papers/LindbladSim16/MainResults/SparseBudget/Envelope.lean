/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Precision
public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Finite

@[expose] public section

/-!
# A single polynomial envelope for all circuit dimensions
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

/-- The external parameters enter through a sum, so a fixed
polynomial here is polynomial in n, d and m and polylogarithmic
in the regularized time-precision ratio. -/
def radius (n d m : ℕ) (τ ε : ℝ) := n+d+m+⌈length τ (ε/2)⌉₊

def height (r : ℕ) := r+inflation r r r

def mesh (r : ℕ) := 11*height r

def digits (r : ℕ) := 2*r+5+(r+1)+mesh r

def lengthCap (r : ℕ) := 1804*height r

def listCap (r : ℕ) := 4*(digits r+1)*r^2*(2*r+1)

def segmentCap (r : ℕ) :=
  segment r (digits r) (mesh r) (lengthCap r) r (listCap r) (lengthCap r+lengthCap r+1)

/-- The final polynomial contains no division, logarithm,
exponent with variable exponent or dependence on unknown operators. -/
def price (r : ℕ) := 4*inflation r r r*segmentCap r

theorem height_bound (hn : n ≤ r) (hd : d ≤ r) (hm : m ≤ r)
    (hl : ⌈length τ ε⌉₊ ≤ r) (he : 0 < ε) :
    length (horizon d n m τ) ε ≤ height r := by
  rw [height,Nat.cast_add]
  exact (length_bound d n m τ he).trans
    (add_le_add ((Nat.le_ceil _).trans (Nat.cast_le.mpr hl))
      (Nat.cast_le.mpr (inflation_mono hd hn hm)))

theorem list_bound (hn : n ≤ r) (hd : d ≤ r) (hl : l ≤ digits r) :
    count d n l ≤ listCap r := by
  rw [SlotTerms.count_eq,listCap]
  gcongr

theorem slot_level (hh : h ≤ lengthCap r) : level h ≤ lengthCap r+lengthCap r+1 :=
  (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le : Nat.clog 2 (h+h+1) ≤ h+h+1).trans
    (by omega)

theorem envelope (d n m : ℕ) (τ : ℝ) (he : 0 < ε) :
    let r := radius n d m τ ε
    let a := budget (horizon d n m τ) (ε/2)
    let l := precision n m τ ε
    segment n l (depth a) (slots a) m (count d n l) (level (slots a)) ≤ segmentCap r := by
  intro r a l
  have hn : n ≤ r := by unfold r radius; omega
  have hd : d ≤ r := by unfold r radius; omega
  have hm : m ≤ r := by unfold r radius; omega
  have hx : ⌈length τ (ε/2)⌉₊ ≤ r := by unfold r radius; omega
  have ht := height_bound hn hd hm hx (half_pos he)
  have hb : depth a ≤ mesh r := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [mesh,Nat.cast_mul,Nat.cast_ofNat]
    exact (Ordinary.mesh _ (half_pos he)).1.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hh : slots a ≤ lengthCap r := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [lengthCap,Nat.cast_mul,Nat.cast_ofNat]
    exact (Ordinary.slot_linear _ (half_pos he)).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hl : l ≤ digits r := (precision_bound d n m τ he).trans
    (Nat.add_le_add (by omega) hb)
  exact monotone hn hl hb hh hm (list_bound hn hd hl) (slot_level hh)

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
