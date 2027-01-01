/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TiePartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison with the actual Gibbs distribution

For a test in the unit interval the centered value has absolute
value at most one. The discrepancy can therefore be charged to
the excess mass alone, with the true partition function retained.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset
variable {n : ℕ} {f : Bits n → ℝ}

/-- The normalized Gibbs expectation for the actual energy. -/
def gibbs (n : ℕ) (b : Bath) (f : Bits n → ℝ) :=
  (∑ z : Bits n, thermal b (energy z)*f z)/(∑ z : Bits n, thermal b (energy z))

private theorem single_mass (b : Bath) (z : Bits n) :
    law (ones (fun _ => target b.rate)) z*(1+b.rate)^n = base b z := by
  have hp : 0 < 1+b.rate := by linarith [b.rate_bounds.1]
  have ht : (1+b.rate)^n = ∏ _ : Fin n, (1+b.rate) := by simp
  rw [law,ht,← prod_mul_distrib,base,hammingWeight,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  cases h : z i <;> simp [ones,target,bern,reverseBits,h,bitToNat] <;> field_simp
  ring

/-- The conditional product target is precisely the normalized
Boltzmann law of the linear reference energy. -/
theorem reference_mass (b : Bath) (f : Bits n → ℝ) :
    reference n b f*(1+b.rate)^n = ∑ z, base b z*f z := by
  rw [reference,avg,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_right_comm,single_mass]

private theorem reference_bounds (b : Bath) (hf : Payoff f) :
    reference n b f ∈ Set.Icc (0:ℝ) 1 := by
  have hp := (target_balanced (n := n) b).physical b.rate_bounds.1
  refine ⟨sum_nonneg fun z _ => mul_nonneg (law_nonneg hp z) (hf z).1,?_⟩
  apply (avg_mono hp (g := fun _ => 1) (fun z => (hf z).2)).trans_eq
  simp [avg,law_total]

private theorem centered_sum (b : Bath) (f : Bits n → ℝ) :
    (∑ z, thermal b (energy z)*f z)-reference n b f*(∑ z : Bits n, thermal b (energy z)) =
      ∑ z, excess b z*(f z-reference n b f) := by
  rw [partition,mul_add,reference_mass,mul_sum]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold excess
  ring

/-- The comparison product equilibrium approximates the true Gibbs
expectation with uniform error over every bath and every event. -/
theorem gibbs_bound (hn : 0 < n) (b : Bath) (hf : Payoff f) :
    |reference n b f-gibbs n b f| ≤ 2000/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz := partition_pos hn b
  have hr := reference_bounds b hf
  have hu : |∑ z, excess b z*(f z-reference n b f)| ≤ ∑ z : Bits n, excess b z := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun z _ => ?_
    have hh := excess_nonneg hn b z
    rw [abs_mul,abs_of_nonneg hh]
    apply mul_le_of_le_one_right hh
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2,(hf z).1,(hf z).2]
  rw [abs_sub_comm,gibbs,div_sub' hz.ne',mul_comm _ (reference n b f),
    centered_sum,abs_div,abs_of_pos hz]
  apply (div_le_div_of_nonneg_right hu hz.le).trans
  rw [div_le_div_iff₀ hz hp,mul_comm,partition]
  have he : 0 ≤ ∑ z : Bits n, excess b z := sum_nonneg fun z _ => excess_nonneg hn b z
  linarith only [he,additional hn b]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
