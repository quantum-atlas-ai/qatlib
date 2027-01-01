/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportResponse.Profile

@[expose] public section

/-!
# Control the full Boolean series by the original perturbation capacity
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportResponse

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}
variable {J : Type} [DecidableEq J] {S T : Finset J} {label : ι → J}
variable [Fintype J]

/-- Uniform weighted bound, including repeated labels and all partial
ordered products. No factor depending on the number of sweeps occurs. -/
theorem bound (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : Disjoint P D) (label : ι → J) :
    mass (profile label X P D) ≤ capacity a w b P D := by
  induction D using Finset.strongInductionOn generalizing P with
  | _ D ih =>
    by_cases ht : active a P D = ∅
    · rw [inactive hx hd hp ht,constant,capacity,ht,card_empty,pow_zero,mul_one]
      exact hx.base P
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    have hm := (mem_inter.mp hi).1
    have hu := hd hm
    have he := erase_ssubset hm
    have hd' := he.le.trans hd
    have hp' := Disjoint.mono_right he.le hp
    rw [capacity_restore w b hi]
    exact step hw.nonneg hw.small (hw.positive _ _) (label i)
      (update hx hd hp hm label)
      ((ih _ he hd' (disjoint_singleton_left.mpr (notMem_erase _ _))).trans (hw.single hu _))
      (ih _ he hd' hp')
      ((ih _ he hd' (disjoint_insert_left.mpr ⟨notMem_erase _ _,hp'⟩)).trans
        (hw.force hu (fun h => disjoint_left.mp hp h hm) _))

theorem root {n s : ℕ} (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : i ∉ D) (hi : w i ≤ 1)
    (hc : (a i).card ≤ n*s) (hs : 32*n*b ≤ 1) (label : ι → J) :
    mass (profile label X {i} D) ≤ 2^s := by
  refine (bound hw hx hd (disjoint_singleton_left.mpr hp) label).trans ?_
  rw [capacity,prod_singleton]
  have hh := (card_le_card (active_single a D i)).trans hc
  refine (mul_le_mul hi (pow_le_pow_right₀ hw.base hh)
    (pow_nonneg (zero_le_one.trans hw.base) _) zero_le_one).trans ?_
  rw [one_mul,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hw.base) _)
    (power_bound hw.nonneg hs) _

end Qatlib.Papers.QImagTime19.MainResults.SupportResponse
