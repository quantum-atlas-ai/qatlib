/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Checked exact integer arithmetic for each elimination step

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- Entrywise multiplication by a common signed integer. -/
def Block.scale (M : Block) (D : ℤ) : Block :=
  ⟨D*M.aa,D*M.ab,D*M.ac,D*M.ad,D*M.az,
    D*M.bb,D*M.bc,D*M.bd,D*M.bz,D*M.cc,
    D*M.cd,D*M.cz,D*M.dd,D*M.dz,D*M.zz⟩

/-- Subtraction of two numerators. -/
def Block.sub (M N : Block) : Block :=
  ⟨M.aa-N.aa,M.ab-N.ab,M.ac-N.ac,M.ad-N.ad,M.az-N.az,
    M.bb-N.bb,M.bc-N.bc,M.bd-N.bd,M.bz-N.bz,M.cc-N.cc,
    M.cd-N.cd,M.cz-N.cz,M.dd-N.dd,M.dz-N.dz,M.zz-N.zz⟩

/-- Candidate exact quotient. Each use is checked by multiplication. -/
def Block.divide (M : Block) (D : ℤ) : Block :=
  ⟨M.aa/D,M.ab/D,M.ac/D,M.ad/D,M.az/D,
    M.bb/D,M.bc/D,M.bd/D,M.bz/D,M.cc/D,
    M.cd/D,M.cz/D,M.dd/D,M.dz/D,M.zz/D⟩

/-- Compare all entries, including the border and its diagonal. -/
def Block.same (M N : Block) : Bool :=
  M.aa == N.aa && M.ab == N.ab && M.ac == N.ac &&
    M.ad == N.ad && M.az == N.az && M.bb == N.bb &&
    M.bc == N.bc && M.bd == N.bd && M.bz == N.bz &&
    M.cc == N.cc && M.cd == N.cd && M.cz == N.cz &&
    M.dd == N.dd && M.dz == N.dz && M.zz == N.zz

/-- Agreement of the integer entries implies identity of the blocks. -/
theorem Block.same_iff (M N : Block) : M.same N = true ↔ M = N := by
  cases M
  cases N
  simp only [same,Bool.and_eq_true,beq_iff_eq,Block.mk.injEq,and_assoc]

/-- Correctness of numerator scaling in real arithmetic. -/
theorem Block.scale_value (M : Block) (D : ℤ) (a b c d z : ℝ) :
    (M.scale D).value a b c d z = D*M.value a b c d z := by
  simp only [scale,value,Int.cast_mul]
  ring

/-- Correctness of numerator subtraction. -/
theorem Block.sub_value (M N : Block) (a b c d z : ℝ) :
    (M.sub N).value a b c d z = M.value a b c d z-N.value a b c d z := by
  simp only [sub,value,Int.cast_sub]
  ring

/-- Only an exactly divisible update passes this test. -/
theorem Block.division {M : Block} (h : ((M.divide D).scale D).same M = true)
    (a b c d z : ℝ) : (D:ℝ)*(M.divide D).value a b c d z = M.value a b c d z := by
  rw [← scale_value,(same_iff _ _).mp h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
