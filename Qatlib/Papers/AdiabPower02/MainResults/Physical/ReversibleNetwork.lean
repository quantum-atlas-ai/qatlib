/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.NandNetwork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fresh-target computation and exact reversal on all basis states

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

/-- Every fresh target contains zero before its first assignment.
The reversible circuit therefore executes the specified NAND network. -/
theorem forward (p : List (Nand n m)) (v : Basis n m)
    (hn : (p.map Nand.target).Nodup) (hz : ∀ i ∈ p.map Nand.target, v.2 i = false) :
    reversibleRun p v = classicalRun p v := by
  induction p generalizing v with
  | nil => rfl
  | cons g p ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    have ht : g.toggle v = g.assign v := by
      have h := hz g.target (by simp)
      simp [Nand.toggle,Nand.assign,h]
    change reversibleRun p (g.toggle v) = classicalRun p (g.assign v)
    rw [ht]
    apply ih _ hn.2
    intro i hi
    have hne : i ≠ g.target := fun e => hn.1 (e ▸ hi)
    simp only [Nand.assign,write,Function.update_of_ne hne]
    exact hz i (by simp [hi])

/-- No data bit is overwritten at any point of the computation. -/
theorem inputs (p : List (Nand n m)) (v : Basis n m) :
    (reversibleRun p v).1 = v.1 := by
  induction p generalizing v with
  | nil => rfl
  | cons g p ih => exact ih (g.toggle v)

/-- Every output tap has the requested value after the forward pass. -/
theorem Network.readout (p : Network n m b) (x : Reg n) (i : Fin b) :
    (reversibleRun p.program (start m x)).2 (p.output i) = p.bits x i := by
  rw [forward _ _ p.fresh (fun _ _ => rfl)]
  rfl

/-- Reversal restores the full input, even if the initial work bits were dirty. -/
theorem backward (p : List (Nand n m)) (v : Basis n m) :
    reversibleRun p.reverse (reversibleRun p v) = v := by
  induction p generalizing v with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons]
    change reversibleRun (p.reverse ++ [g]) (reversibleRun p (g.toggle v)) = _
    rw [reversibleRun,List.foldl_append]
    change g.toggle (reversibleRun p.reverse (reversibleRun p (g.toggle v))) = v
    rw [ih,g.involutive v]

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
