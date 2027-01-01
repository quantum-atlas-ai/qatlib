/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Path estimates for centered matrix powers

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Centered, unscaled, real adjacency. -/
def centered (p : unitInterval) (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => noise p G s(i,j)

omit [Fintype V] in
/-- Edge reversal preserves the real matrix entry. -/
theorem centered_symm (p : unitInterval) (G : SimpleGraph V) : (centered p G).IsSymm := by
  ext i j
  simp only [transpose_apply,centered,Matrix.of_apply,Sym2.eq_swap (a := j) (b := i)]

/-- One further matrix step is exactly a sum over the next vertex. -/
theorem matrix_step {f : V → SimpleGraph V → ℝ} (v : V)
    (h : ∀ i, PathEstimate p k (f i)) :
    PathEstimate p (k+1) (fun G => (centered p G *ᵥ (fun i => f i G)) v) :=
  step_path v h

/-- Matrix powers allow arbitrary bounded end data or a second walk
with the given path estimate. -/
theorem matrix_steps {f : V → SimpleGraph V → ℝ} (v : V) (m : ℕ)
    (h : ∀ i, PathEstimate p k (f i)) :
    PathEstimate p (k+m) (fun G => ((centered p G)^m *ᵥ fun i => f i G) v) := by
  induction m generalizing v with
  | zero => simpa using h v
  | succ m ih =>
    simp_rw [pow_succ',← mulVec_mulVec]
    exact matrix_step v (f := fun i G => ((centered p G)^m *ᵥ fun j => f j G) i) ih

/-- Return to the starting vertex. -/
theorem closed_path (p : unitInterval) (v : V) (m : ℕ) :
    PathEstimate p m (fun G => (centered p G ^ m) v v) := by
  have ht : ∀ i : V, PathEstimate p 0
      (fun _ : SimpleGraph V => if i = v then 1 else 0) := by
    intro i
    exact constant_path _ (by split <;> norm_num)
  simpa [mulVec,dotProduct,mul_ite] using matrix_steps v m ht

/-- The row sum is the unnormalized coordinate reached from the
constant input. -/
def rowSum (p : unitInterval) (G : SimpleGraph V) (v : V) (m : ℕ) :=
  (centered p G ^ m *ᵥ fun _ => (1:ℝ)) v

/-- Multiplication by a second factor restarts the walk at v. -/
theorem restart {f : SimpleGraph V → ℝ} (v : V) (m : ℕ) (h : PathEstimate p k f) :
    PathEstimate p (k+m) (fun G => rowSum p G v m * f G) := by
  have ht := matrix_steps (f := fun _ => f) v m (fun _ => h)
  simpa [rowSum,mulVec,dotProduct,Finset.sum_mul] using ht

/-- A high moment at one fixed coordinate. -/
theorem rooted_power (p : unitInterval) (v : V) (m r : ℕ) :
    PathEstimate p (r*m) (fun G => rowSum p G v m ^ r) := by
  induction r with
  | zero =>
    simpa using (constant_path (V := V) p (a := 1) (by norm_num))
  | succ r ih =>
    simp_rw [Nat.succ_mul,pow_succ']
    exact restart v m ih

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
