/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Sorting
public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Loads

@[expose] public section

/-!
# Charging the scratch, the rejection routines and the outer amplification
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (width width_bound denseCost binary_size space_eq)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

variable {m q b h k u a n : ℕ}

def storage (a u : ℕ) := 13+4*a+logic a u

def relabel (a u : ℕ) := Wires.cellPrice*logic a u+a

def rejection (a u : ℕ) := 3*(2*relabel a u+load a u)+2

def rowPrice (n a u : ℕ) := 3*rejection a u+(1+n)*table a

/-- Explicit polynomial coefficient of the entire elementary circuit,
including the two nested rejection steps and initializations. -/
def polynomial (n a u : ℕ) := storage a u+3*rowPrice n a u+100352

theorem widths (m q b : ℕ) (hu : level h ≤ u) :
    Meters.bits m q b h (Detector.price m q b h)+1 ≤ area b h*storage (letters m q) u := by
  rw [Meters.bits,space_eq,storage]
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  linarith only [logic_bound m q b hu,record_bits m q b h,area_one b h,
    Nat.mul_le_mul hh (alphabet m q)]

theorem changes (m q b : ℕ) (hu : level h ≤ u) :
    Meters.changeCost m q h (Detector.price m q b h) ≤ area b h*relabel (letters m q) u := by
  rw [Meters.changeCost,Wires.price,space_eq,relabel]
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  linarith only [Nat.mul_le_mul_left Wires.cellPrice (logic_bound m q b hu),
    Nat.mul_le_mul hh (alphabet m q)]

theorem reject (hu : level h ≤ u) {v : ℕ} (hv : v ≤ area b h*load (letters m q) u) :
    Meters.rejectCost m q h (Detector.price m q b h) v ≤
      area b h*rejection (letters m q) u := by
  rw [Meters.rejectCost,rejection]
  linarith only [changes m q b hu,hv,area_one b h]

theorem row (n m q b : ℕ) (hu : level h ≤ u) :
    Meters.rowCost n m q b h (Detector.price m q b h) ≤ area b h*rowPrice n (letters m q) u := by
  rw [Meters.rowCost,rowPrice]
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  linarith only [reject hu (inner m q b hu),reject hu (jump m q b hu),
    Nat.mul_le_mul hh (select n m q)]

theorem finite (n m q b k : ℕ) (hu : level h ≤ u) :
    Detector.gates n m q b h k ≤ k*area b h*polynomial n (letters m q) u := by
  rw [Detector.gates,Meters.cost,←Nat.mul_add,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [Native.fullCost,polynomial,show denseCost 1 = 24576 by decide]
  linarith only [row n m q b hu,widths m q b hu,area_one b h]

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
