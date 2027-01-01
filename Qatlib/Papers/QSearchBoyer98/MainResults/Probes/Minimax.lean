/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Probes.Permutation
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite minimax cost in the verified classical probe model
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Probes

open scoped Classical
open Finset

variable {N P Q k t : ℕ}


/-- The optimal worst-input mean for verified search. -/
def benchmark (N t : ℕ) : ℝ := ((N:ℝ)+1)/((t:ℝ)+1)

theorem normalization (N t : ℕ) :
    (N.choose t:ℝ) * benchmark N t = ((N+1).choose (t+1):ℝ) := by
  rw [benchmark,← mul_div_assoc,div_eq_iff (by positivity),mul_comm]
  exact_mod_cast Nat.add_one_mul_choose_eq N t

/-- A finite distribution of tapes, chosen independently of the table,
may be arbitrary. On some table its mean charge is at least the benchmark,
even if we truncate the number of verified probes at N. -/
theorem adversary {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hm : ∑ ω, p ω = 1) (u : Ω → ℕ → Fin N) (ht : 0 < t) (hn : t ≤ N) :
    ∃ A ∈ tables N t, benchmark N t ≤ ∑ ω, p ω * probes (u ω) A := by
  have hpos : (tables N t).Nonempty := card_pos.mp (by rw [count]; exact Nat.choose_pos hn)
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty hpos h
  rw [sum_const,nsmul_eq_mul,count,normalization,sum_comm] at hlt
  apply hlt.not_ge
  calc
    _ = ∑ ω, p ω * ((N+1).choose (t+1):ℝ) := by rw [← sum_mul,hm,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro ω _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast all_orders (u ω) ht) (hp ω)

variable [NeZero N]

/-- Uniform permutations reach the benchmark for each fixed input.
The upper bound is a calculation on the actual sequence of probes. -/
theorem optimal (A : Finset (Fin N)) (ha : 0 < A.card) :
    (∑ σ : Equiv.Perm (Fin N), (probes (order σ) A:ℝ)) /
      Fintype.card (Equiv.Perm (Fin N)) = benchmark N A.card := by
  have hn : A.card ≤ N := by simpa using (card_le_univ A)
  have ht : (0:ℝ) < N.choose A.card := by exact_mod_cast Nat.choose_pos hn
  let Ω := Equiv.Perm (Fin N)
  let S := tables N A.card
  have hc : Fintype.card Ω * (N+1).choose (A.card+1) =
      N.choose A.card * ∑ σ : Ω, probes (order σ) A := by
    calc
      _ = ∑ σ : Ω, ∑ B ∈ S, probes (order σ) B := by
        simp_rw [show ∀ σ : Ω, ∑ B ∈ S, probes (order σ) B =
          (N+1).choose (A.card+1) from fun σ => distinct _ ha (exact_width σ)]
        simp
      _ = ∑ _B ∈ S, ∑ σ : Ω, probes (order σ) A := by
        rw [sum_comm]
        refine sum_congr rfl fun B hB => symmetric B A (mem_powersetCard.mp hB).2
      _ = _ := by simp [S,count]
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ ht.ne'
  rw [← mul_assoc,normalization,mul_comm _ (Fintype.card _ : ℝ)]
  exact_mod_cast hc.symm

/-- At one quarter density the exact finite benchmark is strictly
smaller than four, and approaches four with an explicit correction. -/
theorem quarter (A : Finset (Fin N)) (ha : 4*A.card = N) :
    (∑ σ : Equiv.Perm (Fin N), (probes (order σ) A:ℝ)) /
      Fintype.card (Equiv.Perm (Fin N)) = 4 - 3/((A.card:ℝ)+1) ∧
    benchmark N A.card < 4 := by
  have hh : 0 < A.card := by have := NeZero.ne N; omega
  rw [optimal A hh]
  have he : benchmark N A.card = 4 - 3/((A.card:ℝ)+1) := by
    have hc : (4:ℝ)*A.card = N := by exact_mod_cast ha
    rw [benchmark,← hc]
    field_simp
    ring
  exact ⟨he,by rw [he]; exact sub_lt_self _ (by positivity)⟩

end Qatlib.Papers.QSearchBoyer98.MainResults.Probes
