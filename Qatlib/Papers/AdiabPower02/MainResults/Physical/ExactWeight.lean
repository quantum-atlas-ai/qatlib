/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.WeightNetwork
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ExactDuration
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RegisterLevels
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact classical evaluator and a fixed physical solution time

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

namespace Example

open Cost

open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples

/-- Signed weights for the constant one and the n complemented input bits. -/
def prices (n : ℕ) : Fin (n+1) → ℝ := Fin.cases (n:ℝ) (fun _ => -1)

/-- The signed sum is exactly the Hamming weight. -/
theorem decoded (x : Reg n) :
    decode (prices n) ((trial n).bits x) = weightPot x := by
  rw [values,decode,Fin.sum_univ_succ,← Hamming.cost_eq,IndependentRegister.cost]
  simp only [answer,prices,Fin.cases_zero,Fin.cases_succ,↓reduceIte]
  have hn : (n:ℝ) = ∑ _i : Fin n, (1:ℝ) := by simp
  rw [hn,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (x i) with hx|hx <;> norm_num [hx]

/-- No rounding error at any desired cost precision. -/
theorem evaluates (n : ℕ) (ht : 0 < T) (he : 0 < ε) :
    Evaluates (trial n) (prices n) weightPot (tolerance T ε) := by
  intro x
  rw [decoded,sub_self,abs_zero,tolerance]
  positivity

/-- The classical output is at most n. -/
theorem bounded (x : Reg n) : |weightPot x| ≤ n := by
  rw [← Hamming.cost_eq,IndependentRegister.cost,abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => by split <;> norm_num)]
  exact (Finset.sum_le_sum (g := fun _ => (1:ℝ))
    (fun _ _ => by split <;> norm_num)).trans_eq (by simp)

/-- The operator compiled from these two identical classical networks
evolves the uniform vector along the exact path of the paper. -/
theorem actual (n : ℕ) (T : ℝ) :
    target (weightPot (n := n)) weightPot T *ᵥ Uniform (Reg n) =
      IndependentRegister.run n T T := by
  have h (t : ℝ) : (1-t/T) • initialHamiltonian (weightPot (n := n)) +
      (t/T) • costHamiltonian weightPot = IndependentRegister.ham n (t/T) := by
    rw [← Hamming.full_path,Complex.coe_smul,Complex.coe_smul]
  unfold target
  simp_rw [h]
  rfl

/-- A perfect transfer needs at least one time unit, by the unit-speed bound
on the population difference. -/
theorem one_le (ht : 0 < T) (hh : Bloch.shoot T = 0) : 1 ≤ T := by
  let v := Bloch.physical T
  have h := Bloch.equation T
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope v.z
    (fun s => -T*(1-s)*v.y s) zero_lt_one h.1.2.2 (fun t h => ((Bloch.equation T).2 t h).2.2)
  have hu : v.z 1 = 1 := Bloch.endpoint hh
  have hz : v.z 0 = 0 := (Bloch.start T).2.2
  rw [hu,hz,sub_zero,div_one] at he
  have hm : v.x s ^ 2 + v.y s ^ 2 + v.z s ^ 2 = 1 :=
    Bloch.sphere T (Set.Ioo_subset_Icc_self hs)
  have hy : -v.y s ≤ 1 := by nlinarith [sq_nonneg (v.x s),sq_nonneg (v.z s)]
  have hl := mul_le_of_le_one_right (sub_pos.mpr hs.2).le hy
  nlinarith [mul_le_mul_of_nonneg_left hl ht.le,show 0 ≤ T*s from (mul_pos ht hs.1).le]

end Example

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
