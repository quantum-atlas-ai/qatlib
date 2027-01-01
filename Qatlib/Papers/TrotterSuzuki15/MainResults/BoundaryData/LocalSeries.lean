/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.MeshGap
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The displayed geometric series on the actual repeated block
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


variable {c h s : ℝ}

/-- The constant factor multiplying the step in the geometric
display immediately before (17). -/
def prefactor (k : ℕ) (c : ℝ) := c*(sourceMacroCount 2 (k+1))^2

/-- Its term sequence, retaining the lower order cutoff and
the original physical block size. -/
def series (q k n : ℕ) (c h : ℝ) (j : ℕ) :=
  if j < 2*(k+1) then (0:ℝ) else
    (c*h*(sourceMacroCount 2 (k+1))^2)^(j+1) *
      (n:ℝ)^((j:ℝ)*((q:ℝ)-2)/4+(q:ℝ)/2)

/-- The unnumbered scalar series on page four, linked to its
existing summation definition. -/
def majorant (q k n : ℕ) (c h : ℝ) :=
  anharmonicErrorBound (k+1) q c h (sourceMacroCount 2 (k+1)) n

/-- The geometric ratio of successive nonzero terms. -/
def quotient (q k n : ℕ) (c h : ℝ) := prefactor k c*h*width n^(q-2)

/-- The first term of the unnumbered display after (16). -/
def initialTerm (q k n : ℕ) (c h : ℝ) :=
  prefactor k c^(2*(k+1)+1) * h^(2*(k+1)+1) *
    width n^(2*q+2*(k+1)*(q-2))

/-- Factor a scalar summand using the fourth root of the
physical occupation index. -/
theorem term_eq (hq : 2 ≤ q) (k n : ℕ) (c h : ℝ) {j : ℕ} (hj : 2*(k+1) ≤ j) :
    series q k n c h j = (prefactor k c*h)^(j+1) * width n^(2*q+j*(q-2)) := by
  rw [series,ite_eq_right (not_lt.mpr hj),width_power (by positivity),
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq,prefactor]
  push_cast
  rw [show ((2:ℝ)*q+j*((q:ℝ)-2))/4 = j*((q:ℝ)-2)/4+(q:ℝ)/2 by ring,
    mul_right_comm c h]

/-- All further nonzero terms are successive multiples of
the first by a single geometric ratio. -/
theorem geometric (hq : 2 ≤ q) (k n : ℕ) (c h : ℝ) (j : ℕ) :
    series q k n c h (j+2*(k+1)) =
      initialTerm q k n c h * quotient q k n c h ^ j := by
  rw [term_eq hq k n c h (Nat.le_add_left _ _),initialTerm,quotient,
    show j+2*(k+1)+1 = (2*(k+1)+1)+j by omega,
    show 2*q+(j+2*(k+1))*(q-2) = (2*q+2*(k+1)*(q-2))+(q-2)*j by ring,
    pow_add,pow_add,mul_pow,mul_pow,pow_mul]
  ring

/-- For a geometric ratio between zero and one half the
series converges, lies above its first term and is bounded by
twice that term. -/
theorem series_bounds (hq : 2 ≤ q) (hc : 0 < c) (hh : 0 ≤ h)
    (hr : quotient q k n c h ≤ 1/2) :
    Summable (series q k n c h) ∧
    initialTerm q k n c h ≤ majorant q k n c h ∧
    majorant q k n c h ≤ 2*initialTerm q k n c h := by
  have hw : 0 ≤ width n := Real.rpow_nonneg (by positivity) _
  have hf : 0 ≤ prefactor k c := by unfold prefactor;positivity
  have hr₀ : 0 ≤ quotient q k n c h := by unfold quotient;positivity
  have hr₁ : quotient q k n c h < 1 := by linarith
  have hi : 0 ≤ initialTerm q k n c h := by unfold initialTerm;positivity
  have hs : Summable (fun j => series q k n c h (j+2*(k+1))) := by
    simpa only [geometric hq] using (summable_geometric_of_lt_one hr₀ hr₁).mul_left
      (initialTerm q k n c h)
  refine ⟨(summable_nat_add_iff _).mp hs,?_⟩
  have hz : ∑ j ∈ Finset.range (2*(k+1)), series q k n c h j = 0 :=
    Finset.sum_eq_zero (fun _ hj => ite_eq_left (Finset.mem_range.mp hj))
  have he : majorant q k n c h = initialTerm q k n c h * (1 - quotient q k n c h)⁻¹ := by
    change (∑' j, series q k n c h j) = _
    rw [← hs.sum_add_tsum_nat_add',hz,zero_add]
    simp_rw [geometric hq]
    rw [tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr₁]
  rw [he,mul_comm 2]
  have hp : 0 < 1 - quotient q k n c h := by linarith
  refine ⟨le_mul_of_one_le_right hi ?_,mul_le_mul_of_nonneg_left ?_ hi⟩
  · exact (one_le_inv₀ hp).mpr (by linarith)
  exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
