/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Basis
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sparse structure rows for the scaled finite Lie family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

variable {d : ℕ} {B : ℝ}

/-- The translation bracket with a family member advances the
derivative index without changing the current scale. -/
theorem step (B : ℝ) (i : Fin (d+1)) :
    ad drift.gen (family d B (some i)) = (B⁻¹)^i.val • direction d (i.val+1) := by
  rw [family,map_sub,map_smul,advance]
  split_ifs <;> simp [self_ad]

/-- At each nonterminal index the next scaled coordinate has
coefficient exactly B in the translation bracket. -/
theorem step_eq (hb : 0 < B) (i : Fin (d+1)) (hi : i.val < d) :
    ad drift.gen (family d B (some i)) =
      B • family d B (some ⟨i.val+1,by omega⟩) := by
  rw [step,extra _ _ _ (by intro h;have he := congrArg Fin.val h;exact Nat.succ_ne_zero _ he)]
  simp only [pow_succ',mul_smul,smul_inv_smul₀ hb.ne']

/-- A derivative direction always has a real row of absolute
sum at most B, with the terminal row identically zero. -/
theorem step_row (hb : 0 < B) (i : Fin (d+1)) :
    Row (family d B) (ad drift.gen (family d B (some i))) B := by
  by_cases hi : i.val < d
  · rw [step_eq hb i hi]
    exact ((unit_row _ _).smul _).mono (by rw [abs_of_pos hb,mul_one])
  rw [step,show i.val = d by omega,exhausted,smul_zero]
  exact ⟨0,map_zero _,by simpa using hb.le⟩

/-- Taking the negative preserves the absolute row budget. -/
theorem negate_row {Y : Operator Packet} (h : Row (family d B) Y B) :
    Row (family d B) (-Y) B := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_smul] using h.smul (-1)

/-- All structure rows close inside the finite basis with a
bound independent of the polynomial degree. -/
theorem row (hb : 0 < B) (i j : Index d) :
    Row (family d B) (ad (family d B i) (family d B j)) B := by
  have hz : Row (family d B) 0 B := ⟨0,map_zero _,by simpa using hb.le⟩
  have ha (k : Fin (d+1)) (hk : k ≠ 0) :
      Row (family d B) (ad (family d B (some 0)) (family d B (some k))) B := by
    have he : ad (direction d 0) (family d B (some k)) = 0 := by
      rw [extra _ _ _ hk,map_smul,commute,smul_zero]
    rw [second,back_eq,left_sub,he,zero_sub]
    exact negate_row (step_row hb k)
  rcases i with _|i <;> rcases j with _|j
  · rw [self_ad];exact hz
  · exact step_row hb j
  · rw [reverse_ad];exact negate_row (step_row hb i)
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · rw [hj,self_ad];exact hz
    exact ha _ hj
  by_cases hj : j = 0
  · rw [hj,reverse_ad]
    exact negate_row (ha _ hi)
  rw [extra _ _ _ hi,extra _ _ _ hj,ad_scale,map_smul,commute,smul_zero,smul_zero]
  exact hz

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
