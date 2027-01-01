/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Decomposition
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Loops

@[expose] public section

/-!
# Counted finite loops for evaluating a table of local shapes

One scalar accumulation costs one cell in addition to the cost of
its operand. Finite index enumeration is independent of the angles.
This model uses exact complex arithmetic and elementary phase cells.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

/-- The existing counted sum also accounts for unequal cell costs. -/
theorem variable_sum (g : Fin n → ℂ × ℕ) :
    Message.Loops.sum n g =
      (∑ i, (g i).1,∑ i, ((g i).2 + 1)) := by
  induction n with
  | zero => simp [Message.Loops.sum]
  | succ n ih =>
    rw [Message.Loops.sum,ih,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]

/-- Traverse exactly the indicated entries in a fixed finite numbering. -/
def scan {ι : Type} (S : Finset ι) (g : ι → ℂ × ℕ) :=
  Message.Loops.sum (Fintype.card S) fun i => g (((Fintype.equivFin S).symm i).val)

/-- The scan returns the actual finite sum and one accumulation per entry. -/
theorem scan_spec {ι : Type} (S : Finset ι) (g : ι → ℂ × ℕ) :
    scan S g = (∑ i ∈ S, (g i).1,∑ i ∈ S, ((g i).2 + 1)) := by
  rw [scan,variable_sum]
  congr 1
  · rw [← Finset.sum_attach S]
    exact Equiv.sum_comp (Fintype.equivFin S).symm (fun i => (g i.val).1)
  · rw [← Finset.sum_attach S]
    exact Equiv.sum_comp (Fintype.equivFin S).symm (fun i => (g i.val).2 + 1)

/-- The scan cost is controlled by an upper bound for individual entries. -/
theorem scan_bound {ι : Type} (S : Finset ι) (g : ι → ℂ × ℕ) {d : ℕ}
    (h : ∀ i ∈ S, (g i).2 ≤ d) :
    (scan S g).2 ≤ S.card * (d+1) := by
  rw [scan_spec]
  simpa using Finset.sum_le_sum (s := S) fun i hi => Nat.succ_le_succ (h i hi)

/-- A product that accumulates the cost of each computed operand. -/
def multiply : (n : ℕ) → (Fin n → ℂ × ℕ) → ℂ × ℕ
  | 0,_ => (1,0)
  | n+1,g =>
    let a := multiply n (fun i => g i.castSucc)
    let b := g (Fin.last n)
    (a.1*b.1,a.2+(b.2+1))

/-- Each factor contributes its own cost and a multiplication. -/
theorem multiply_spec (g : Fin n → ℂ × ℕ) :
    multiply n g = (∏ i, (g i).1,∑ i, ((g i).2 + 1)) := by
  induction n with
  | zero => simp [multiply]
  | succ n ih => rw [multiply,ih,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
