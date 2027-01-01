/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowTail
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AngularTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integer frequencies and exact counts in the centered cubes

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


/-- The momentum index in (39), before reducing modulo the side length. -/
abbrev Frequency (d : ℕ) := Fin d → ℤ

/-- Squared Euclidean length of an integer vector, denoted by m² in (39). -/
def frequencySq (m : Frequency d) : ℝ := ∑ i, (m i : ℝ)^2

/-- A closed cube of integer frequencies. -/
def integerCube (d r : ℕ) : Finset (Frequency d) :=
  Fintype.piFinset fun _ => Icc (-(r : ℤ)) (r : ℤ)

/-- One layer between two successive centered cubes. -/
def integerShell (d r : ℕ) := integerCube d (r+1) \ integerCube d r

theorem integerCube_mem {m : Frequency d} :
    m ∈ integerCube d r ↔ ∀ i, -(r : ℤ) ≤ m i ∧ m i ≤ (r : ℤ) := by
  simp [integerCube,Fintype.mem_piFinset]

theorem integerCube_card (d r : ℕ) : #(integerCube d r) = (2*r+1)^d := by
  have h : #(Icc (-(r : ℤ)) (r : ℤ)) = 2*r+1 := by rw [Int.card_Icc]; omega
  simp [integerCube,Fintype.card_piFinset,h]

theorem integerCube_mono {s : ℕ} (h : r ≤ s) : integerCube d r ⊆ integerCube d s := by
  intro m hm
  exact integerCube_mem.mpr fun i => by
    have := integerCube_mem.mp hm i
    omega

theorem integerCube_zero (d : ℕ) : integerCube d 0 = {0} := by
  ext m
  simp only [integerCube_mem,mem_singleton,funext_iff,Pi.zero_apply]
  constructor
  · intro h i
    have := h i
    omega
  · intro h i
    simp [h i]

theorem integerShell_card (d r : ℕ) :
    (#(integerShell d r) : ℝ) = (2*((r:ℝ)+1)+1)^d - (2*(r:ℝ)+1)^d := by
  have h : integerCube d r ⊆ integerCube d (r+1) := integerCube_mono (Nat.le_succ _)
  rw [integerShell,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),
    integerCube_card,integerCube_card]
  push_cast
  rfl

/-- Every finite set of integer momenta lies inside one of these cubes. -/
theorem integerCube_cover (s : Finset (Frequency d)) :
    ∃ r, 0 < r ∧ s ⊆ integerCube d r := by
  let f (m : Frequency d) := univ.sup fun i => (m i).natAbs
  refine ⟨s.sup f + 1,Nat.succ_pos _,?_⟩
  intro m hm
  apply integerCube_mem.mpr
  intro i
  have hu := (le_sup (s:=univ) (f:=fun i => (m i).natAbs) (mem_univ i)).trans
    (le_sup (f:=f) hm)
  omega

theorem frequencySq_zero (d : ℕ) : frequencySq (0 : Frequency d) = 0 := by
  simp [frequencySq]

theorem frequencySq_coord (m : Frequency d) (i : Fin d) :
    (m i : ℝ)^2 ≤ frequencySq m :=
  single_le_sum (f:=fun j => (m j : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem frequencySq_upper {m : Frequency d} (hm : m ∈ integerCube d r) :
    frequencySq m ≤ d * (r:ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin d, (r:ℝ)^2 := by
      apply sum_le_sum
      intro i _
      have h : |(m i : ℝ)| ≤ (r:ℝ) := by
        rw [abs_le]
        exact_mod_cast integerCube_mem.mp hm i
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp

theorem frequencySq_lower {m : Frequency d} (hm : m ∉ integerCube d r) :
    ((r:ℝ)+1)^2 ≤ frequencySq m := by
  rw [integerCube_mem] at hm
  push Not at hm
  obtain ⟨i,hi⟩ := hm
  have ha : (r:ℤ)+1 ≤ |m i| := by rw [abs_eq_max_neg]; omega
  have hb : (r:ℝ)+1 ≤ |(m i : ℝ)| := by exact_mod_cast ha
  apply le_trans _ (frequencySq_coord m i)
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hb 2

theorem frequencySq_one {m : Frequency d} (hm : m ≠ 0) : 1 ≤ frequencySq m := by
  simpa using frequencySq_lower (r:=0) (m:=m) (by simpa [integerCube_zero] using hm)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
