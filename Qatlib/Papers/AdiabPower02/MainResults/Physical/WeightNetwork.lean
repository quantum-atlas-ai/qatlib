/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A linear-size NAND network for additive bit costs

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

namespace Example

open Cost

/-- The first source is the untouched work zero. Every other source is one
of the original input bits. -/
def source (i : Fin (n+1)) : Wire n (n+2) :=
  Fin.cases (Sum.inr 0) Sum.inl i

/-- Each output lies strictly beyond the untouched zero. -/
theorem disjoint (i : Fin (n+1)) : source i ≠ Sum.inr i.succ := by
  cases i using Fin.cases <;> simp [source]

/-- A NAND with coincident controls produces the negated bit. -/
def instruction (i : Fin (n+1)) : Nand n (n+2) :=
  ⟨source i,source i,i.succ,disjoint i,disjoint i⟩

/-- One constant one and n complemented input bits. -/
def trial (n : ℕ) : Network n (n+2) (n+1) where
  program := (List.finRange (n+1)).map instruction
  fresh := by
    rw [List.map_map]
    exact (List.nodup_finRange _).map (show Function.Injective
      (Nand.target ∘ (instruction (n := n))) from Fin.succ_injective _)
  output := Fin.succ

/-- The intended output word for a given input. -/
def answer (x : Reg n) (i : Fin (n+1)) : Bool := Fin.cases true (fun j => !(x j)) i

/-- Each NAND computes the specified bit independently of all previous written bits. -/
theorem result (v : Basis n (n+2)) (hz : v.2 0 = false) (i : Fin (n+1)) :
    (instruction i).result v = answer v.1 i := by
  cases i using Fin.cases <;> simp [instruction,source,Nand.result,read,answer,hz]

/-- The untouched zero is preserved. -/
theorem zero (v : Basis n (n+2)) (hz : v.2 0 = false) (i : Fin (n+1)) :
    ((instruction i).assign v).2 0 = false := by
  simp only [instruction,Nand.assign,write,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),hz]

/-- Evaluate any subsequence of the circuit. -/
theorem assignments (S : List (Fin (n+1))) (v : Basis n (n+2)) (hz : v.2 0 = false)
    (i : Fin (n+1)) :
    (classicalRun (S.map instruction) v).2 i.succ =
      if i ∈ S then answer v.1 i else v.2 i.succ := by
  induction S generalizing v with
  | nil => simp [classicalRun]
  | cons j S ih =>
    change (classicalRun (S.map instruction) ((instruction j).assign v)).2 i.succ = _
    rw [ih _ (zero v hz j)]
    by_cases h : i = j
    · subst i
      simp [Nand.assign,write,result v hz,show (instruction j).target = j.succ from rfl]
    · simp [Nand.assign,write,h,show (instruction j).target = j.succ from rfl]

/-- The concrete network computes its full specified output. -/
theorem values (x : Reg n) : (trial n).bits x = answer x := by
  funext i
  change (classicalRun ((List.finRange (n+1)).map instruction) (start (n+2) x)).2 i.succ = _
  rw [assignments _ _ rfl,ite_eq_left (List.mem_finRange i)]
  rfl

/-- Both the number of returned bits and the number of NAND gates are n+1. -/
theorem size (n : ℕ) : Within (trial n) ((n:ℝ)+1) := by
  simp [Within,trial]

end Example

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
