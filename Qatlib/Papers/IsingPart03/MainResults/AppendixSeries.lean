/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.IsingPart03.MainResults.SpinGlass

@[expose] public section

/-!
# Weight grouping for the Ising partition function

The quadratic weight enumerator groups even-degree edge selections by their size,
as in [Lidar2004], Appendix A, Eq. (A3).
-/

open scoped BigOperators
open Qatlib.Papers.IsingPart03.MainResults

namespace Qatlib.Papers.IsingPart03.MainResults

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The coefficient at degree `k` is the signed sum over even selections of exactly `k` edges.
The degree bound is the total number of edges in the source graph. -/
theorem qwgt_edge_weight_series (A : Matrix V E (ZMod 2)) (w : E → ZMod 2) (lam : ℂ) :
    qwgt A (dg w) lam 1 =
      ∑ k ∈ Finset.range (Fintype.card E + 1), lam ^ k *
        ∑ b ∈ Finset.univ.filter (fun b : E → ZMod 2 => suppCard b = k),
          if A.mulVec b = 0 then sgn (∑ e, b e * ((dg w).mulVec b) e) else 0 := by
  classical
  let coefficient (b : E → ZMod 2) : ℂ :=
    if A.mulVec b = 0 then sgn (∑ e, b e * ((dg w).mulVec b) e) else 0
  have hbound (b : E → ZMod 2) :
      suppCard b ∈ Finset.range (Fintype.card E + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      suppCard b = ∑ e, (b e).val := rfl
      _ ≤ ∑ _ : E, 1 := Finset.sum_le_sum fun e _ =>
        Nat.le_of_lt_succ (ZMod.val_lt (b e))
      _ = Fintype.card E := by simp
  calc
    qwgt A (dg w) lam 1 = ∑ b, lam ^ suppCard b * coefficient b := by
      unfold qwgt
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : A.mulVec b = 0 <;> simp [coefficient, h, mul_comm]
    _ = ∑ k ∈ Finset.range (Fintype.card E + 1),
        ∑ b ∈ Finset.univ.filter (fun b : E → ZMod 2 => suppCard b = k),
          lam ^ suppCard b * coefficient b := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := suppCard) (fun b _ => hbound b) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2]

/-- A uniform binary edge sign is absorbed into the edge weight. This gives both the
ferromagnetic and the antiferromagnetic sum in [Lidar2004], Appendix A, Eq. (A4). -/
theorem qwgt_uniform_edge_sign (A : Matrix V E (ZMod 2)) (w : ZMod 2) (lam : ℂ) :
    qwgt A (dg (fun _ => w)) lam 1 =
      ∑ b : E → ZMod 2, if A.mulVec b = 0 then (sgn w * lam) ^ suppCard b else 0 := by
  classical
  unfold qwgt
  apply Finset.sum_congr rfl
  intro b _
  have hparity : (∑ e, b e * ((dg (fun _ : E => w)).mulVec b) e) =
      (suppCard b : ZMod 2) * w := by
    calc
      _ = ∑ e, b e * w := by
        apply Finset.sum_congr rfl
        intro e _
        rw [dg, Matrix.mulVec_diagonal]
        calc
          _ = (b e * b e) * w := by ring
          _ = _ := by rw [Qatlib.Papers.IsingPart03.MainResults.mul_self]
      _ = _ := by rw [suppCard, Nat.cast_sum, Finset.sum_mul]; simp
  rw [hparity, sgn_natCast_mul, mul_pow, one_pow, mul_one]

/-- For uniform edge signs, each degree coefficient counts only zero-parity edge selections.
The two signs in [Lidar2004], Appendix A, Eq. (A5) appear in the degree weight. -/
theorem qwgt_uniform_edge_series (A : Matrix V E (ZMod 2)) (w : ZMod 2) (lam : ℂ) :
    qwgt A (dg (fun _ => w)) lam 1 =
      ∑ k ∈ Finset.range (Fintype.card E + 1), (sgn w * lam) ^ k *
        ∑ b ∈ Finset.univ.filter (fun b : E → ZMod 2 => suppCard b = k),
          if A.mulVec b = 0 then 1 else 0 := by
  classical
  have hzero : qwgt A (dg (fun _ => 0)) (sgn w * lam) 1 =
      qwgt A (dg (fun _ => w)) lam 1 := by
    rw [qwgt_uniform_edge_sign, qwgt_uniform_edge_sign, sgn_zero, one_mul]
  rw [← hzero, qwgt_edge_weight_series]
  simp [dg]

end Qatlib.Papers.IsingPart03.MainResults
