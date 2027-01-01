/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.GateWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Straight-line NAND evaluation with explicit work bits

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

/-- The data register and the work register have independent widths. -/
abbrev Basis (n m : ℕ) := Reg n × Reg m

/-- Controls can read either input bits or work bits. -/
abbrev Wire (n m : ℕ) := Fin n ⊕ Fin m

/-- Read one specified wire. -/
def read (v : Basis n m) : Wire n m → Bool := Sum.elim v.1 v.2

/-- A single Boolean instruction. Controls may coincide with each other, but
neither is the output. The target is a work bit. -/
structure Nand (n m : ℕ) where
  /-- Left input. -/
  left : Wire n m
  /-- Right input. -/
  right : Wire n m
  /-- Output address. -/
  target : Fin m
  /-- First control is preserved. -/
  separateLeft : left ≠ Sum.inr target
  /-- Second control is preserved. -/
  separateRight : right ≠ Sum.inr target

/-- Classical value of the instruction. -/
def Nand.result (g : Nand n m) (v : Basis n m) :=
  !(read v g.left && read v g.right)

/-- Replace a work bit, keeping all inputs. -/
def write (v : Basis n m) (j : Fin m) (z : Bool) : Basis n m :=
  (v.1,Function.update v.2 j z)

/-- The ordinary, irreversible assignment used to specify angle evaluation. -/
def Nand.assign (g : Nand n m) (v : Basis n m) := write v g.target (g.result v)

/-- The reversible truth table XORs the result into an arbitrary target.
This operation acts on at most three wires. -/
def Nand.toggle (g : Nand n m) (v : Basis n m) :=
  write v g.target (v.2 g.target ^^ g.result v)

/-- The gate leaves every other wire untouched. -/
theorem unchanged (v : Basis n m) {i : Wire n m} {j : Fin m} (z : Bool)
    (h : i ≠ Sum.inr j) : read (write v j z) i = read v i := by
  cases i with
  | inl => rfl
  | inr k =>
    have hk : k ≠ j := fun e => h (congrArg Sum.inr e)
    exact Function.update_of_ne hk _ _

/-- Reversibility holds on the entire basis, irrespective of the work content. -/
theorem Nand.involutive (g : Nand n m) : Function.Involutive g.toggle := by
  intro v
  have he : g.result (g.toggle v) = g.result v := by
    rw [result,toggle,unchanged _ _ g.separateLeft,unchanged _ _ g.separateRight]
    rfl
  rw [toggle,he,toggle]
  simp [write]

/-- Classical simulation in execution order. -/
def classicalRun (p : List (Nand n m)) (v : Basis n m) : Basis n m :=
  p.foldl (fun u g => g.assign u) v

/-- Reversible simulation in execution order. -/
def reversibleRun (p : List (Nand n m)) (v : Basis n m) : Basis n m :=
  p.foldl (fun u g => g.toggle u) v

/-- A circuit with one fresh output per NAND and specified output taps.
Unwritten work bits provide the Boolean constant zero. -/
structure Network (n m b : ℕ) where
  /-- NANDs in their execution order. -/
  program : List (Nand n m)
  /-- No work bit is assigned twice. -/
  fresh : (program.map Nand.target).Nodup
  /-- Each returned bit has a specified work location. -/
  output : Fin b → Fin m

/-- The work register starts with all bits zero. -/
def start (m : ℕ) (x : Reg n) : Basis n m := (x,fun _ => false)

/-- Classical output of the given circuit, allowing any intermediate garbage. -/
def Network.bits (p : Network n m b) (x : Reg n) : Reg b :=
  fun i => (classicalRun p.program (start m x)).2 (p.output i)

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
