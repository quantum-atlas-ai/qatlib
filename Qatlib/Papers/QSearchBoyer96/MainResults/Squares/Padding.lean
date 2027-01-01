/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Calibrating the dyadic grid by adding only unmarked entries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive


/-- The phase register is a power of two chosen from the input size alone. -/
def width (N : ℕ) := dyadic (pi*sqrt N)

/-- Slightly enlarge the table to put its square-root scale near P/π.
The extra positions are always unmarked. -/
def population (N : ℕ) := ⌊((width N:ℝ)/pi)^2⌋₊ + 1

/-- Less than twice the requested number of Fourier labels. -/
theorem width_bounds (hN : 0 < N) : pi * sqrt N ≤ width N ∧ (width N:ℝ) < 2*pi*sqrt N := by
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  exact ⟨covers _,(dyadic_lt (by nlinarith [Real.two_le_pi] : 2 ≤ pi * sqrt N)).trans_eq
    (by ring)⟩

/-- The squared spacing error is at most one extra table slot. -/
theorem population_bounds (N : ℕ) :
    ((width N:ℝ)/pi)^2 < population N ∧
      (population N:ℝ) ≤ ((width N:ℝ)/pi)^2 + 1 := by
  rw [population,Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (by positivity)) _⟩

/-- The unmarked padding includes at least one extra slot. -/
theorem larger (N : ℕ) : N < population N := by
  have h : sqrt N ≤ (width N:ℝ)/pi := by
    rw [le_div_iff₀ Real.pi_pos,mul_comm]
    exact covers _
  have hi := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2).trans_lt (population_bounds N).1
  rw [Real.sq_sqrt (by positivity)] at hi
  exact_mod_cast hi

theorem population_le (hN : 0 < N) : population N ≤ 4*N := by
  have h : (width N:ℝ)/pi < 2*sqrt N := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith only [(width_bounds hN).2]
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
  have hu : (population N:ℝ) < 4*(N:ℝ)+1 := by linarith only [hh,(population_bounds N).2]
  exact Nat.le_of_lt_succ (by exact_mod_cast hu)

/-- The enlarged sampler has a legitimate nonempty address register. -/
theorem positive_size (N : ℕ) : 0 < population N :=
  lt_of_le_of_lt (Nat.zero_le _) (larger N)

/-- Embed the marked subset by the literal inclusion of the old addresses. -/
def pad (S : Finset (Fin N)) :=
  S.map (Fin.castLEEmb (larger N).le)

theorem pad_size (S : Finset (Fin N)) : (pad S).card = S.card :=
  Finset.card_map _

/-- No padding-dependent increase of the marked cardinality. -/
theorem pad_interior (S : Finset (Fin N)) : (pad S).card < population N :=
  (pad_size S).trans_lt ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N) |>.trans_lt
    (larger N))

/-- Original addresses use the original predicate. -/
theorem marked (S : Finset (Fin N)) (i : Fin N) :
    Fin.castLEEmb (larger N).le i ∈ pad S ↔ i ∈ S := by
  simp [pad]

/-- Padded addresses have a fixed negative response. -/
theorem unused (S : Finset (Fin N)) (i : Fin (population N)) (hi : N ≤ i.val) :
    i ∉ pad S := by
  intro h
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
  exact not_le_of_gt j.isLt hi

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
