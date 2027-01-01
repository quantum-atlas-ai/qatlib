/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingTrials
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical motion under the finite q = 3 Hamiltonian

The state is complex and time is measured in the units of Eq. (20).
In the parameter s = t/T the derivative contains T times the
unscaled Hamiltonian, including its full driver coefficient.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Matrix Finset Tunneling
variable {n : ℕ} {s T a b : ℝ} {ψ : ℝ → Fin (n+1) → ℂ}

/-- Right side of the rescaled Schrödinger equation for the finite
matrix of Eq. (20) at q = 3, in the symmetric weight basis. -/
def velocity (T s : ℝ) (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :=
  (-Complex.I * (T:ℂ)) * ∑ j, (symH 3 n s i j : ℂ) * z j

/-- A normalized physical trajectory of duration T, parameterized by
s = t/T. Derivatives at the endpoints are one-sided. No choice of
initial phase or initial state is imposed in this lower bound. -/
def Evolution (T : ℝ) (ψ : ℝ → Fin (n+1) → ℂ) : Prop :=
  0 < T ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, (∑ i, ‖ψ s i‖^2) = 1 ∧
    ∀ i, HasDerivWithinAt (fun r => ψ r i) (velocity T s (ψ s) i) (Set.Icc (0:ℝ) 1) s

private theorem abs_driver (hn : 1000000 ≤ n) (i j : Fin (n+1)) :
    |spinH0 n i j| ≤ 3*(n:ℝ)^3 := by
  have hv : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have he : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith
  have hr : radius n i.val ≤ 1 := by
    have ht : 1/(n:ℝ) ≤ 1/1000000 := by gcongr
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one,by linarith [sq_nonneg (position n i.val-1/2)]⟩
  have hp (k : Fin (n+1)) : 0 ≤ spinSx n i k := by
    unfold spinSx
    split
    · positivity
    split <;> positivity
  have hs : spinSx n i j ≤ n :=
    (single_le_sum (f := fun k => spinSx n i k) (fun k _ => hp k) (mem_univ j)).trans
      ((spin_row i).trans (mul_le_of_le_one_right (by positivity) hr))
  have ho : |unitDriver n i j| ≤ 3*(n:ℝ) := by
    rw [unitDriver,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,abs_le]
    split <;> constructor <;> linarith [hp j]
  rw [spinH0,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul he ho (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

private theorem abs_problem (hn : 1000000 ≤ n) (i j : Fin (n+1)) :
    |symHP 3 n i j| ≤ 3*(n:ℝ)^3 := by
  have hp : 0 < n := by omega
  rw [symHP]
  by_cases h : i=j
  · subst j
    rw [diagonal_apply_eq]
    have hh := problem_bounds hn (Nat.le_of_lt_succ i.isLt)
    have ho : |problemLayer n i.val| ≤ 18 := by rw [abs_of_nonneg hh.1]; exact hh.2
    rw [problemLayer,scale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8/(n:ℝ)^3)] at ho
    field_simp at ho
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  · rw [diagonal_apply_ne _ h,abs_zero]
    positivity

/-- Coarse entrywise bound on the unscaled Hamiltonian. -/
theorem entry_bound (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i j : Fin (n+1)) : |symH 3 n s i j| ≤ 3*(n:ℝ)^3 := by
  rw [symH,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith only [mul_le_mul_of_nonneg_left (abs_driver hn i j) (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left (abs_problem hn i j) hs.1]

/-- Each component of a physical trajectory has norm at most one. -/
theorem amplitude_le (he : Evolution T ψ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin (n+1)) :
    ‖ψ s i‖ ≤ 1 :=
  (le_abs_self _).trans (component_bound (x := fun j => ‖ψ s j‖) (he.2 s hs).1 i)

/-- Polynomial upper bound on coordinate speed per unit physical time. -/
theorem velocity_bound (hn : 1000000 ≤ n) (he : Evolution T ψ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (n+1)) : ‖velocity T s (ψ s) i‖ ≤ 6*T*(n:ℝ)^4 := by
  have hp := he.1
  rw [velocity,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,one_mul]
  have h (j : Fin (n+1)) : ‖(symH 3 n s i j : ℂ)*ψ s j‖ ≤ 3*(n:ℝ)^3 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (amplitude_le he hs j)).trans
      (entry_bound hn hs i j)
  apply (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum (fun j _ => h j))) hp.le).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  have hx : (n:ℝ)+1 ≤ 2*n := by
    linarith [show (1000000:ℝ) ≤ n by exact_mod_cast hn]
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ T*(n:ℝ)^3)]

/-- Coordinate motion on a physical trajectory over any part of the path. -/
theorem amplitude_motion (hn : 1000000 ≤ n) (he : Evolution T ψ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (i : Fin (n+1)) :
    ‖ψ b i-ψ a i‖ ≤ 6*T*(n:ℝ)^4*|b-a| := by
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => ψ t i) (f' := fun t => velocity T t (ψ t) i)
    (fun s hs => (he.2 s hs).2 i) (fun s hs => velocity_bound hn he hs i) ha hb

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
