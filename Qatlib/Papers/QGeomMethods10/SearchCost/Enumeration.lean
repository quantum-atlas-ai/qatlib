/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting sample histories and intersection-search costs

[QGeomMethods10], Sections 3 and 4.2. With one increment on every draw, the
sampling loop stops after exactly as many draws as marked indices. Its complete
histories can be counted in the ideal uniform model. The online cost expression
in Equation (3) can also be compared with the batch expression at the same
average degree. These calculations concern the sampling and arithmetic models.
-/

public section

namespace Qatlib.Papers.QGeomMethods10

/-- Among all histories of k indexed draws from k marked indices, exactly k!
hit every mark. Each history has the same mass for independent uniform draws. -/
theorem complete_sampling_histories (k : ℕ) :
    Nat.card {f : Fin k → Fin k // Function.Surjective f} = k.factorial := by
  let e : {f : Fin k → Fin k // Function.Surjective f} ≃ Equiv.Perm (Fin k) :=
    { toFun := fun f => Equiv.ofBijective f.val
        ⟨Finite.injective_iff_surjective.mpr f.property, f.property⟩
      invFun := fun p => ⟨p, p.surjective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- At zero marks the exact-counting scale printed in Section 3 is positive
for every database size, whereas every multiple of the simplified scale vanishes. -/
theorem zero_mark_counting_scale (n : ℕ) (c : ℝ) :
    c * Real.sqrt ((0 : ℝ) * n) < Real.sqrt ((0 + 1) * ((n : ℝ) - 0 + 1)) := by
  simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add, one_mul, sub_zero]
  positivity

/-- Summing the per-object square-root scales is bounded by the batch scale
using the total number of ordered incidences, even for unequal row sizes. -/
theorem online_sum_le_batch_scale (n : ℕ) (degree : Fin n → ℕ) :
    (∑ i, Real.sqrt ((n : ℝ) * degree i)) ≤
      n * Real.sqrt (∑ i, (degree i : ℝ)) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : Fin n => Nat.cast_nonneg (α := ℝ) n)
    (fun i => Nat.cast_nonneg (α := ℝ) (degree i))
  simpa only [Real.sqrt_mul (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)] using h

/-- For a single intersecting unordered pair among n objects the average degree
is 2/n. The right-hand scale printed in Equation (3) fails to bound its
left-hand scale uniformly over this family, even up to an arbitrary constant. -/
theorem sparse_pair_cost_separation (c : ℝ) (hc : 0 ≤ c) :
    ∃ n : ℕ, 2 ≤ n ∧ c * ((n : ℝ) * Real.sqrt n * (2 / n)) <
      n * Real.sqrt ((2 / (n : ℝ)) * n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * c ^ 2 + 2)
  have hn2 : (2 : ℝ) < n := by nlinarith
  have hnpos : (0 : ℝ) < n := by linarith
  refine ⟨n, le_of_lt (by exact_mod_cast hn2), ?_⟩
  rw [div_mul_cancel₀ _ hnpos.ne']
  have hcancel : (n : ℝ) * Real.sqrt n * (2 / n) = 2 * Real.sqrt n := by
    field_simp
  rw [hcancel]
  have hs := Real.sq_sqrt hnpos.le
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hb : 2 * c < Real.sqrt n * Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow (Real.sqrt n), hs, ht]
    nlinarith
  nlinarith [mul_lt_mul_of_pos_right hb (Real.sqrt_pos.2 hnpos),
    congrArg (· * Real.sqrt 2) hs]

end Qatlib.Papers.QGeomMethods10
