/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.HighModes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp oscillator gap on each high-mode complement
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- On a wave above the retained modes, one creation step can
be moved to the test wave after dropping its low component. -/
theorem High.pair (h : High (n+1) g) (c : ℂ) (f : Wave 1) :
    inner ℂ (c • mode 0 + up f) g = inner ℂ (remainderWave n f) (down g) := by
  rw [inner_add_left,inner_smul_left,h 0 (by omega),mul_zero,zero_add,adjoint_down,
    remainderWave,map_sub,inner_sub_left,h.raised,sub_zero]

/-- The spectral gap at level n implies the next estimate in
dual form on the range of creation plus the vacuum. -/
theorem High.next_bound (h : High (n+1) g)
    (ih : ∀ f : Wave 1, High n f → 2*(n:ℝ)*‖f‖^2 ≤ ‖down f‖^2)
    (c : ℂ) (f : Wave 1) :
    2*((n+1:ℕ):ℝ)*‖inner ℂ (c • mode 0 + up f) g‖^2 ≤
      ‖c • mode 0 + up f‖^2*‖down g‖^2 := by
  have h₁ : 2*((n+1:ℕ):ℝ)*‖remainderWave n f‖^2 ≤ ‖up (remainderWave n f)‖^2 := by
    rw [Nat.cast_succ,up_norm]
    linarith only [ih _ (high_remainder n f)]
  have h₂ := h₁.trans ((remainder_up n f).trans (raised_bound c f))
  rw [h.pair]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (norm_inner_le_norm _ _) 2) (by positivity)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

/-- Sharp lower bound for the annihilation norm on the
orthogonal complement of the first n number modes. The
induction uses density of the vacuum and the creation range. -/
theorem High.gap (h : High n g) : 2*(n:ℝ)*‖g‖^2 ≤ ‖down g‖^2 := by
  induction n generalizing g with
  | zero => simpa only [Nat.cast_zero,mul_zero,zero_mul] using sq_nonneg ‖down g‖
  | succ n ih =>
    have hh : 2*((n+1:ℕ):ℝ)*‖inner ℂ g g‖^2 ≤ ‖g‖^2*‖down g‖^2 :=
      creation_dense.induction_on
        (p := fun z => 2*((n+1:ℕ):ℝ)*‖inner ℂ z (inclusion 1 g)‖^2 ≤ ‖z‖^2*‖down g‖^2)
        (inclusion 1 g)
        (isClosed_le (continuous_const.mul ((continuous_id.inner continuous_const).norm.pow 2))
          ((continuous_norm.pow 2).mul continuous_const))
        (fun ⟨c,f⟩ => h.next_bound @ih c f)
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),sq (‖g‖^2),← mul_assoc,mul_comm (‖g‖^2)] at hh
    rcases (norm_nonneg g).eq_or_lt with he|he
    · rw [← he,zero_pow (by decide),mul_zero]
      exact sq_nonneg _
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos he)).mp hh

/-- A quantitative completeness estimate on every smooth
input, without prior use of a Hilbert basis. -/
theorem remainder_bound (n : ℕ) (f : Wave 1) :
    2*(n:ℝ)*‖remainderWave n f‖^2 ≤ ‖up f‖^2 := by
  refine (high_remainder n f).gap.trans (le_trans ?_ (remainder_up n f))
  rw [up_norm]
  exact le_add_of_nonneg_right (by positivity)

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
