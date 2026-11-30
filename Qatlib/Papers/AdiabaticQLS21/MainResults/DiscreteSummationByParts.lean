/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Discrete adiabatic summation by parts

The ideal walk is the ordered unitary product. Once the projected
commutator in Appendix C, equation (C1), is available, the off-diagonal
sum in Lemma 14 is an exact difference of boundary terms minus two
summed corrections.

## References

* [CostaEtAl2022]
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.AdiabaticQLS21

variable {R : Type} [Ring R] [StarMul R]

/-- The ideal adiabatic product, ordered with the new step on the left. -/
def idealWalk (K : ℕ → unitary R) : ℕ → unitary R
  | 0 => 1
  | n + 1 => K n * idealWalk K n

private theorem star_idealWalk_succ_mul (K : ℕ → unitary R) (n : ℕ) :
    star (idealWalk K (n + 1) : R) * (K n : R) = star (idealWalk K n : R) := by
  change star ((K n : R) * (idealWalk K n : R)) * (K n : R) = _
  rw [star_mul, mul_assoc, Unitary.coe_star_mul_self, mul_one]

/-- The unscaled Z correction at step `n+1`. The first two terms
are time differences and the last two form the defect commutator. -/
def summationDefect (W : ℕ → R) (K : ℕ → unitary R) (H : ℕ → R) (n : ℕ) : R :=
  (H (n + 2) - H (n + 1)) * (K (n + 1) : R) +
    ((K (n + 1) : R) - (K n : R)) * H (n + 1) +
    (W (n + 1) - (K (n + 1) : R)) * H (n + 1) -
    H (n + 1) * (W (n + 1) - (K (n + 1) : R))

private theorem transport_sandwich (u : unitary R) (A P Q : R) :
    star (u : R) * (((u : R) * Q * star (u : R)) * A *
      ((u : R) * P * star (u : R))) * (u : R) =
      Q * star (u : R) * A * (u : R) * P := by
  calc
    _ = (star (u : R) * (u : R)) * (Q * star (u : R) * A * (u : R) * P) *
        (star (u : R) * (u : R)) := by noncomm_ring
    _ = _ := by rw [Unitary.coe_star_mul_self, one_mul, mul_one]

omit [StarMul R] in
private theorem telescope (f : ℕ → R) (l : ℕ) :
    (∑ n ∈ Finset.range l, (f (n + 1) - f n)) = f l - f 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Equations (77)–(79), conditional on the projected commutator identity
from Appendix C. The factors of the inverse step count have already been
absorbed into the two unscaled finite differences. -/
theorem discrete_adiabatic_summation_by_parts
    (W : ℕ → R) (K : ℕ → unitary R) (X H Y : ℕ → R) (P Q : R)
    (hcomm : ∀ n,
      let U : R := idealWalk K n
      let Pn := U * P * star U
      let Qn := U * Q * star U
      Qn * X n * Pn = Qn * (H n * W n - W n * H n) * Pn)
    (l : ℕ) :
    let U : ℕ → R := fun n => idealWalk K n
    let edge := fun n => Q * star (U n) * H (n + 1) * U (n + 1) * P * Y (n + 1)
    let correction := fun n =>
      Q * star (U (n + 1)) *
        (summationDefect W K H n * U (n + 1) * P * Y (n + 1) +
          H (n + 2) * (K (n + 1) : R) * U (n + 1) * P * (Y (n + 2) - Y (n + 1)))
    (∑ n ∈ Finset.range l, Q * star (U (n + 1)) * X (n + 1) * U (n + 1) * P * Y (n + 1)) =
      (edge l - edge 0) - ∑ n ∈ Finset.range l, correction n := by
  dsimp only
  let U : ℕ → R := fun n => idealWalk K n
  let edge := fun n => Q * star (U n) * H (n + 1) * U (n + 1) * P * Y (n + 1)
  let correction := fun n =>
    Q * star (U (n + 1)) *
      (summationDefect W K H n * U (n + 1) * P * Y (n + 1) +
        H (n + 2) * (K (n + 1) : R) * U (n + 1) * P * (Y (n + 2) - Y (n + 1)))
  change (∑ n ∈ Finset.range l, Q * star (U (n + 1)) * X (n + 1) * U (n + 1) * P * Y (n + 1)) =
    (edge l - edge 0) - ∑ n ∈ Finset.range l, correction n
  have hframe (n : ℕ) :
      Q * star (U n) * X n * U n * P = Q * star (U n) * (H n * W n - W n * H n) * U n * P := by
    have h := congrArg (fun a => star (U n) * a * U n) (hcomm n)
    simpa only [U, transport_sandwich] using h
  have hstep (n : ℕ) :
      Q * star (U (n + 1)) * X (n + 1) * U (n + 1) * P * Y (n + 1) =
        (edge (n + 1) - edge n) - correction n := by
    have hnext : U (n + 2) = (K (n + 1) : R) * U (n + 1) := rfl
    have hprev : star (U (n + 1)) * (K n : R) = star (U n) :=
      star_idealWalk_succ_mul K n
    dsimp only [edge, correction]
    rw [hframe (n + 1), ← hprev, hnext]
    unfold summationDefect
    noncomm_ring
  rw [Finset.sum_congr rfl (fun n _ => hstep n), Finset.sum_sub_distrib, telescope]

end Qatlib.Papers.AdiabaticQLS21
