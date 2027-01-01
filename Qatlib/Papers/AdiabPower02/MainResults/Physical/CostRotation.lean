/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One rotation count per classical cost bit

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

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

/-- Each bit contribution can be arbitrarily signed and may wrap around the
circle many times. Counts are chosen once, outside the data register. -/
theorem select (hL : 0 < L) (x : ℝ) :
    ∃ z : ℤ, z.natAbs ≤ 9*L^2 ∧ ‖turn (z*alpha) - turn x‖ ≤ 2*π/L := by
  obtain ⟨z,hz,he⟩ := fixed (show 1 ≤ (L:ℝ) by exact_mod_cast hL)
    (show Int.fract x ∈ Set.Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  have hc : turn (Int.fract x) = turn x := by
    rw [← mul_one (turn _),← turn_int ⌊x⌋,← turn_add,Int.fract_add_floor]
  rw [hc] at he
  refine ⟨z,?_,he⟩
  have hi : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← hi] at hz
  exact_mod_cast hz

/-- All bit rotations for one time coefficient. -/
def Counts (w : Fin b → ℝ) (t : ℝ) (L : ℕ) (z : Fin b → ℤ) :=
  ∀ i, (z i).natAbs ≤ 9*L^2 ∧
    ‖turn (z i * alpha) - turn (angle t (w i))‖ ≤ 2*π/L

/-- Supplied by fixed-angle synthesis on each bit. -/
theorem counts (hL : 0 < L) (w : Fin b → ℝ) (t : ℝ) : ∃ z, Counts w t L z := by
  choose z hz using fun i => select hL (angle t (w i))
  exact ⟨z,hz⟩

/-- Sum over the actual output taps, for any state of the work bits. -/
theorem sum_bound {z : Fin b → ℤ} (hz : Counts w t L z) (y : Reg b) (S : Finset (Fin b)) :
    ‖turn (∑ i ∈ S, contribution z y i) -
      turn (∑ i ∈ S, if y i then angle t (w i) else 0)‖ ≤ S.card * (2*π/L) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_succ,add_mul,one_mul,add_comm ((S.card:ℝ) * _)]
    refine (combine _ _ _ _).trans (add_le_add ?_ ih)
    cases hy : y i
    · simp only [contribution,hy,Bool.false_eq_true,↓reduceIte,sub_self,norm_zero]
      positivity
    · simpa only [contribution,hy,↓reduceIte] using (hz i).2

/-- Separate the arithmetic approximation of the cost from the choice of
a finite word for each bit. Neither requires a phase oracle. -/
theorem bound {z : Fin b → ℤ} (hz : Counts w t L z) (hp : Evaluates p w f δ) :
    ‖block p z - HamiltonianEvolution (costHamiltonian f) t‖ ≤
      b*(2*π/(L:ℝ)) + |t| * δ := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hp (ZeroStr n))
  rw [block,costHamiltonian_evolution,diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  have hi := sum_bound hz (p.bits x) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,← weights] at hi
  have ht := dist_triangle (output z (p.bits x)) (turn (angle t (decode w (p.bits x))))
    (turn (angle t (f x)))
  simp only [dist_eq_norm] at ht
  rw [← ideal_phase]
  exact ht.trans (add_le_add hi ((scalar_error _ _ _).trans
    (mul_le_mul_of_nonneg_left (hp x) (abs_nonneg t))))

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
