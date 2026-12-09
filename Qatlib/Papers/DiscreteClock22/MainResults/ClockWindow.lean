/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ControlledPropagator
public import Qatlib.Papers.DiscreteClock22.MainResults.GaussianTail
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform controlled evolution on a localized clock Gaussian

The finite version of [DiscreteClock22], Lemma 7 uses a uniform
Hamiltonian difference bound on adjacent clock cells, including the seam.
The shorter cyclic path controls the Hamiltonian near the Gaussian center.
Outside the window, the norm bound is weighted by the exponential Gaussian
tail independently of the number of clock cells.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of grid edges on a shortest cyclic path from `c` to `j`. -/
def clockRadius (c j : ZMod N) : ℕ := min (j - c).val (N - (j - c).val)

omit [NeZero N] in
private theorem forward_bound (H : ZMod N → Matrix ι ι ℂ) (c : ZMod N)
    {e : ℝ} (hH : ∀ j, ‖H (j + 1) - H j‖ ≤ e) (m : ℕ) :
    ‖H (c + (m : ZMod N)) - H c‖ ≤ (m : ℝ) * e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hH (c + (m : ZMod N))
    simp only [Nat.cast_succ, ← add_assoc]
    calc
      _ ≤ ‖H (c + (m : ZMod N) + 1) - H (c + (m : ZMod N))‖ +
          ‖H (c + (m : ZMod N)) - H c‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle (H (c + (m : ZMod N) + 1)) (H (c + (m : ZMod N))) (H c)
      _ ≤ e + (m : ℝ) * e := add_le_add h ih
      _ = _ := by ring

/-- Adjacent-step control yields the Hamiltonian distance bound along the
shorter cyclic route, with no discontinuity hidden at the grid seam. -/
theorem clock_radius_bound (H : ZMod N → Matrix ι ι ℂ) {e : ℝ}
    (hH : ∀ j, ‖H (j + 1) - H j‖ ≤ e) (c j : ZMod N) :
    ‖H j - H c‖ ≤ (clockRadius c j : ℝ) * e := by
  let m := (j - c).val
  have hmN : m ≤ N := (ZMod.val_lt (j - c)).le
  have hj : c + (m : ZMod N) = j := by
    dsimp [m]
    rw [ZMod.natCast_zmod_val]
    abel
  have hc : j + ((N - m : ℕ) : ZMod N) = c := by
    rw [Nat.cast_sub hmN, ZMod.natCast_self, zero_sub]
    dsimp [m]
    rw [ZMod.natCast_zmod_val]
    abel
  change ‖H j - H c‖ ≤ (min m (N - m) : ℕ) * e
  rcases le_total m (N - m) with hm | hm
  · rw [min_eq_left hm]
    simpa only [hj] using forward_bound H c hH m
  · rw [min_eq_right hm, norm_sub_rev]
    simpa only [hc] using forward_bound H j hH (N - m)

/-- Actual controlled evolution of the Gaussian, bounded by the local
Hamiltonian slope plus the exponential tail. The large-register dimension
and the number of clock cells do not enter the error prefactor. -/
theorem clock_gauss_control (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (t : ℝ) (ψ : ι → ℂ) {δ σ C M : ℝ} (c : ZMod N) (r : ℕ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) (hbound : ∀ j, ‖H j‖ ≤ M) :
    ‖clockState (fun j i =>
      (HamiltonianEvolution (Matrix.blockDiagonal H) t *ᵥ
        (fun z => gaussState δ σ c z.2 * ψ z.1)) (i, j) -
      gaussState δ σ c j * (HamiltonianEvolution (H c) t *ᵥ ψ) i)‖ ^ 2 ≤
      ((|t| * ((r : ℝ) * (C * δ))) ^ 2 +
        (6 * Real.exp (9 / 4) * Real.exp (-2 * ((δ / σ) * r) ^ 2)) * (|t| * (2 * M)) ^ 2) *
      ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  let S : Finset (ZMod N) := Finset.univ.filter (fun j => clockRadius c j < r)
  have hnear (j : ZMod N) (hj : j ∈ S) : ‖H j - H c‖ ≤ (r : ℝ) * (C * δ) := by
    have hj' : clockRadius c j ≤ r := (Finset.mem_filter.mp hj).2.le
    exact (clock_radius_bound H hstep c j).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') (mul_nonneg hC hδ.le))
  have hfar (j : ZMod N) (_ : j ∉ S) : ‖H j - H c‖ ≤ 2 * M := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hbound j) (hbound c))
  have htail := gauss_tail c Sᶜ r hδ hσ hlo hhi (fun j hj => by
    have hn := Finset.mem_compl.mp hj
    change r ≤ clockRadius c j
    exact le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)))
  apply (clock_exp_window H hH t ψ δ σ c S (by positivity) (by positivity) hnear hfar).trans
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right htail (sq_nonneg _))) (sq_nonneg _)

end Qatlib.Papers.DiscreteClock22.MainResults
