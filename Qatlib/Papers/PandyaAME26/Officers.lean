/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PandyaAME26.State

/-!
oq_implements: ame-four-six-levels

# Quantum officers from Pandya's AME(4,6) state

Fixing a and b gives an officer on c and d. Both marginals are taken on row
and column sums of outer products, including those formed by distinct rows
or distinct columns.

[PandyaAME26], Section II, Equation (1) and Table 1.
[Paper, revision 2](https://arxiv.org/abs/2610.16673v2).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Papers.PandyaAME26

noncomputable section

/-- The double-six-level vector in the (i,j) square of the officers' grid. -/
def officer (i j : Level) : Pair → ℂ :=
  flatten .ab (i, j)

/-- Trace out d in the cross outer product `|v⟩⟨w|`. -/
def traceD (v w : Pair → ℂ) : Matrix Level Level ℂ :=
  fun k k' => ∑ l : Level, v (k, l) * star (w (k', l))

/-- Trace out c in the cross outer product `|v⟩⟨w|`. -/
def traceC (v w : Pair → ℂ) : Matrix Level Level ℂ :=
  fun l l' => ∑ k : Level, v (k, l) * star (w (k, l'))

/-- The 36 officers have squared norm one and are pairwise orthogonal. -/
theorem officer_orthonormal (x y : Pair) :
    (∑ z : Pair, star (officer x.1 x.2 z) * officer y.1 y.2 z) =
      if x = y then 1 else 0 := by
  have h := congrArg (fun m : Matrix Pair Pair ℂ => m y x) (flatten_mul_adjoint .ab)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, officer,
    mul_comm, eq_comm] using h

/-- Row cross terms with d discarded, from AC|BD. -/
theorem officer_rows_traceD (i i' : Level) :
    (∑ j : Level, traceD (officer i j) (officer i' j)) =
      if i = i' then 1 else 0 := by
  ext k k'
  have h := congrArg (fun m : Matrix Pair Pair ℂ => m (i, k) (i', k'))
    (flatten_mul_adjoint .ac)
  by_cases he : i = i' <;>
    simpa [Matrix.sum_apply, traceD, officer, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flatten, assemble, Fintype.sum_prod_type, Matrix.one_apply, he] using h

/-- Column cross terms with d discarded, from BC|AD. -/
theorem officer_cols_traceD (j j' : Level) :
    (∑ i : Level, traceD (officer i j) (officer i j')) =
      if j = j' then 1 else 0 := by
  ext k k'
  have h := congrArg (fun m : Matrix Pair Pair ℂ => m (j, k) (j', k'))
    (flatten_mul_adjoint .bc)
  by_cases he : j = j' <;>
    simpa [Matrix.sum_apply, traceD, officer, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flatten, assemble, Fintype.sum_prod_type, Matrix.one_apply, he] using h

/-- Row cross terms with c discarded, from AD|BC. -/
theorem officer_rows_traceC (i i' : Level) :
    (∑ j : Level, traceC (officer i j) (officer i' j)) =
      if i = i' then 1 else 0 := by
  ext l l'
  have h := congrArg (fun m : Matrix Pair Pair ℂ => m (i, l) (i', l'))
    (flatten_mul_adjoint .ad)
  by_cases he : i = i' <;>
    simpa [Matrix.sum_apply, traceC, officer, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flatten, assemble, Fintype.sum_prod_type, Matrix.one_apply, he] using h

/-- Column cross terms with c discarded, from BD|AC. -/
theorem officer_cols_traceC (j j' : Level) :
    (∑ i : Level, traceC (officer i j) (officer i j')) =
      if j = j' then 1 else 0 := by
  ext l l'
  have h := congrArg (fun m : Matrix Pair Pair ℂ => m (j, l) (j', l'))
    (flatten_mul_adjoint .bd)
  by_cases he : j = j' <;>
    simpa [Matrix.sum_apply, traceC, officer, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flatten, assemble, Fintype.sum_prod_type, Matrix.one_apply, he] using h

end

end Qatlib.Papers.PandyaAME26
