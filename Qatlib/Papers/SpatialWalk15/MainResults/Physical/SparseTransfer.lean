/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Detuning of two actual endpoints in a sparse random graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- Simultaneous graph conditions needed at a pair of sites. -/
def Separated (G : Sample m) (i j : Site m) :=
  Far G i j ∧ TriangleFreeAt G i ∧ TriangleFreeAt G j ∧
    window m < |valence G i-valence G j|

/-- The true bulk matrix obeys its own comparison inequality. -/
theorem Controls.dominated (h : Controls G v a t) :
    Dominated (bulk G) (bulk G) := by
  rw [bulk_eq G h.1]
  exact graph_dominated G (degree_pos h.1)

/-- Adjacency scaling preserves the absence of any graph edge. -/
theorem Controls.support (h : Controls G v a t) : Supported G (bulk G) := by
  rw [bulk_eq G h.1]
  exact graph_support _ _

/-- The two local energy levels differ by the actual degree imbalance
divided by d². This dominates the trial errors on the selected event. -/
theorem Controls.imbalance (h : Controls G v a t) (hij : Separated G i j) :
    separation m ≤ |localEnergy (bulk G) (ket j) - localEnergy (bulk G) (ket i)| := by
  have hd := degree_pos h.1
  rw [localEnergy,localEnergy,h.local_square,h.local_square,add_sub_add_left_eq_sub,
    ← sub_div,abs_div,abs_of_nonneg (sq_nonneg (degree m)),abs_sub_comm]
  have he := div_le_div_of_nonneg_right hij.2.2.2.le (sq_nonneg (degree m))
  rw [window_energy] at he
  refine le_trans ?_ he
  unfold separation
  linarith [pow_nonneg (small_pos h.1).le 27]

/-- The exact two-site protocol gives vanishing fidelity on the sparse
sequence, for every waiting time, without using a reduced Hamiltonian. -/
theorem Controls.transfer (h : Controls G v a t) (hij : Separated G i j) (r : ℝ) :
    transmit G i j (degree m) r ≤ leakage m^2 := by
  have hh := h.principal.1
  have hi := transfer_local hh h.support hij.2.1 hij.1
  have hj := transfer_local hh h.support hij.2.2.1 hij.1.symm
  rw [ends_comm j i] at hj
  have hu := h.local_mode h.dominated i hi
  have hv := h.local_mode h.dominated j hj
  have he := hv.detuned hu (hh.add (ends_hermitian i j)) h.error_le (separation_pos h.1)
    (h.imbalance hij) (-r)
  rw [transmit_eq,← bulk_eq G h.1]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
