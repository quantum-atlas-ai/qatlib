/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeEndToEnd

@[expose] public section

/-!
# Coherent direct sums of the cyclic Fourier word family

[Kitaev1995], Section 5, p. 21. Each value of the modulus supplies
a Fourier branch and its own initialized physical register.
The dependent direct sum retains the modulus and controls the
joint error on superpositions of branches. The family theorem
uses a separately instantiated circuit for each modulus.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The positive moduli representable at the source width. -/
abbrev CyclicModulus (n : ℕ) := {c : Fin (2^n+1) // 0 < c.val}

/-- The actual modulus is the value stored in a valid control branch. -/
def CyclicModulus.value {n : ℕ} (c : CyclicModulus n) : ℕ := c.1.val

/-- Every control branch indexes a nonempty cyclic group. -/
instance {n : ℕ} (c : CyclicModulus n) : NeZero c.value :=
  ⟨Nat.ne_of_gt c.2⟩

/-- Every valid modulus is at most the source capacity. -/
theorem cyclic_modulus_le {n : ℕ} (c : CyclicModulus n) : c.value ≤ 2^n :=
  Nat.le_of_lt_succ c.1.isLt

/-- Each branch may have its own physical workspace width. The
common precision gives the stated error on arbitrary joint
amplitudes supported on all valid modulus and data pairs. -/
theorem cyclic_modulus_word_family {n : ℕ} (hn : 0 < n) (η : ℝ)
    (hη : 0 < η) (hη₁ : η ≤ 1) (N : CyclicModulus n → ℕ)
    (L : ∀ c : CyclicModulus n, CyclicNativeLayout c.value n
      (multiscalePhaseSamples ((2*n-2)+1) (cyclicTrialTolerance n η)) (n+1) (N c)) :
    ∃ words : (c : CyclicModulus n) → Circuit (Reg (N c)),
      (∀ c : CyclicModulus n, QueryCount (words c) = 0) ∧
      ∀ v : (c : CyclicModulus n) → QState (ZMod c.value),
        ∑ c : CyclicModulus n, ∑ i, ‖Run 1 (words c) (cyclicNativeInitial (L c) (v c) 0) i -
          cyclicNativeInitial (L c) (cyclicFourierMatrix c.value *ᵥ v c) 0 i‖^2 ≤
          η^2*(∑ c : CyclicModulus n, ∑ i, ‖v c i‖^2) := by
  let ε := cyclicTrialTolerance n η
  have hbranch (c : CyclicModulus n) :
      ∃ word : Circuit (Reg (N c)), QueryCount word = 0 ∧
        ∀ v : QState (ZMod c.value),
          ∑ i, ‖Run 1 word (cyclicNativeInitial (L c) v 0) i -
            cyclicNativeInitial (L c) (cyclicFourierMatrix c.value *ᵥ v) 0 i‖^2 ≤
            η^2*(∑ i, ‖v i‖^2) := by
    have hq := cyclic_modulus_le c
    have hw : c.value < 2^(n+1) := by
      rw [pow_succ]
      have hh : 0 < 2^n := by positivity
      omega
    obtain ⟨hε,hε₁,hprec⟩ := cyclic_trial_tolerance_spec hq η hη hη₁
    obtain ⟨B,_,hcounts,_,hr⟩ :=
      cyclic_native_eq25 hn hq (Nat.le_succ _) hw ε hε hε₁ (L c)
    refine ⟨_,hcounts,?_⟩
    intro v
    have hnq : 0 ≤ (c.value : ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε.le
    have hsq := pow_le_pow_left₀ (by positivity :
      0 ≤ 2*Real.sqrt ((c.value : ℝ)*ε)) hprec 2
    rw [mul_pow,Real.sq_sqrt hnq] at hsq
    have hscale : (c.value : ℝ)*(2*ε) ≤ η^2 := by nlinarith only [hsq,hnq]
    exact (hr v).trans (mul_le_mul_of_nonneg_right hscale (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  choose words hquery herr using hbranch
  refine ⟨words,hquery,?_⟩
  intro v
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => herr c (v c)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
