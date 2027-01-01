/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Rates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Choice of the mesh before the graph size

For q=k+1, let n=qLj and choose L blocks of t^4 j clauses. The original
mean incident degree is t^4. The common Poisson mean at step i is the
integer (L−i)t^4 j, while each private mean is i t^4 j.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter

/-- Number of problem sites. -/
def size (k L j : ℕ) := (k+1)*L*j

/-- Number of sparse tuples per step. -/
def blockSize (t j : ℕ) := t^4*j

/-- Exact incidence relation, counting raw coordinates with multiplicity. -/
theorem dimension (k t L j : ℕ) : L*blockSize t j * (k+1) = t^4 * size k L j := by
  unfold size blockSize
  ring

/-- At each point the total mean is dn/q, and the common block
is exactly the indicated fraction of that mean. -/
theorem fraction (k t L j i : ℕ) (hL : 0 < L) (hi : i ≤ L) :
    (↑((L-i)*blockSize t j : ℕ) : ℝ) =
        (1 - (i:ℝ)/L) * ((t:ℝ)^4 * size k L j / ((k:ℝ)+1)) ∧
    (↑(i*blockSize t j : ℕ) : ℝ) =
        (i:ℝ)/L * ((t:ℝ)^4 * size k L j / ((k:ℝ)+1)) := by
  unfold blockSize size
  rw [Nat.cast_mul,Nat.cast_sub hi]
  push_cast
  constructor <;> field_simp

/-- The number of steps can be fixed once the degree, depth and
forbidden interval are known. -/
theorem mesh (k t p : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ L : ℕ, 0 < L ∧ ∀ j : ℕ,
      (load k (cutoff t) p : ℝ) * blockSize t j ≤ (b-a) * size k L j := by
  let C := (load k (cutoff t) p : ℝ) * (t:ℝ)^4
  have h : 0 < (b-a) * ((k:ℝ)+1) := mul_pos (sub_pos.mpr hab) (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (C / ((b-a) * ((k:ℝ)+1)))
  have hL' : 0 < (L:ℝ) := lt_of_le_of_lt (div_nonneg (by unfold C;positivity) h.le) hL
  refine ⟨L,Nat.cast_pos.mp hL',fun j => ?_⟩
  have hs := mul_le_mul_of_nonneg_right ((div_lt_iff₀ h).mp hL).le (Nat.cast_nonneg (α := ℝ) j)
  unfold C at hs
  unfold blockSize size
  push_cast
  linarith only [hs]

/-- Classical geometry in the original sparse model. The constants may
depend on t and on the fixed finite grid. Only separate paired laws are
assumed. The endpoint separation is an additional explicit premise. -/
def Geometry (k t : ℕ) (θ : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ L : ℕ, 0 < L →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      sparseGap (Fin (size k L j)) k L (blockSize t j) a b θ (rare C (size k L j)) ∧
      sparseEnd (Fin (size k L j)) k L (blockSize t j) a θ (rare C (size k L j))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
