/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Adaptive.PartialAddressPathPoincare
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.AdiabaticDefs

@[expose] public section

/-!
# Poincaré inequality on the unary clock path with a fixed endpoint

The clock of [AharonovEtAl2007Adiabatic], Eq. (8), has one edge between each pair
of consecutive times. When the coordinate at time zero vanishes, the squared
norm is bounded by `L²` times the sum of the squared edge differences. This is
the path estimate needed for a variational proof of Lemma 3.5.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxPoincare
open Qatlib.Papers.AdiabEquiv04.MainResults.Model (normSq)
open scoped BigOperators

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A real vector on the clock line anchored at zero satisfies the path energy bound. -/
private theorem real_clock_poincare {L : ℕ} (f : Fin (L + 1) → ℝ) (hzero : f 0 = 0) :
    ∑ i, (f i) ^ 2 ≤ (L : ℝ) ^ 2 * ∑ j : Fin L, (f j.succ - f j.castSucc) ^ 2 := by
  let g : ℕ → ℝ := fun j => if hj : j < L + 1 then f ⟨j, hj⟩ else 0
  have hval (i : Fin (L + 1)) : g i.val = f i := by
    unfold g
    rw [dite_eq_left i.isLt]
  have hg0 : g 0 = 0 := by
    have h := hval 0
    simpa [hzero] using h
  have henergy : pathEnergy g 0 L = ∑ j : Fin L, (f j.succ - f j.castSucc) ^ 2 := by
    rw [pathEnergy, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    change (g j.succ.val - g j.castSucc.val) ^ 2 = _
    rw [hval, hval]
  have hp (i : Fin (L + 1)) : (f i) ^ 2 ≤ (L : ℝ) * pathEnergy g 0 L := by
    have hi : i.val ≤ L := by omega
    have h := interval_square g 0 i.val (Nat.zero_le _)
    rw [hg0, sub_zero, Nat.sub_zero, hval] at h
    exact h.trans (mul_le_mul (by exact_mod_cast hi) (energy_mono g 0 L 0 i.val le_rfl hi)
      (energy_nonneg g 0 i.val) (Nat.cast_nonneg L))
  rw [Fin.sum_univ_succ, hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, ← henergy]
  calc
    _ ≤ ∑ _ : Fin L, (L : ℝ) * pathEnergy g 0 L := Finset.sum_le_sum (fun i _ => hp i.succ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- On `L+1` clock sites with value zero at time zero, the squared complex vector norm is at most
`L²` times the sum of squared edge differences. -/
theorem anchored_clock_poincare {L : ℕ} (v : Fin (L + 1) → ℂ) (hzero : v 0 = 0) :
    normSq v ≤ (L : ℝ) ^ 2 * ∑ l : Fin L, Complex.normSq (v l.succ - v l.castSucc) := by
  have hre := real_clock_poincare (fun i => (v i).re) (by simp [hzero])
  have him := real_clock_poincare (fun i => (v i).im) (by simp [hzero])
  have he (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  simp only [normSq, he, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib, mul_add]
  exact add_le_add hre him

end Qatlib.Papers.AdiabEquiv04.MainResults
