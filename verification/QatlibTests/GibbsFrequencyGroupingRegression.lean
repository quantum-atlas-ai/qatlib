/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GibbsSource.SourceForms.SourceFrequencyKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section


/-! Strict consumers for source frequency grouping.

The statements retain the real source weight and its physical half, allow
repeated labels, and consume complete matrix-unit transitions. The completely
degenerate case tests coherent cancellation; no separate-label vanishing,
input positivity, or desired target kernel is supplied as a hypothesis.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SourceForms
open Matrix
open scoped BigOperators

set_option warningAsError true
set_option autoImplicit false

namespace GibbsFrequencyGroupingRegression

/-- Literal `W/2` zero form, for an arbitrary finite label type and arbitrary
complex input matrices. There is no distinct-frequency premise. -/
example {D : ℕ} {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (ν : ι → ℝ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D) (Fin D) ℂ)
    (hz : (∑ a : ι, ∑ b : ι,
      ((ckgSourceWeight β (ν a) (ν b) / 2 : ℝ) : ℂ) *
        hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)).re = 0) :
    parentFactor ρ (∑ a, A a) X = 0 :=
  ckgSourcePlainForm_re_eq_zero_imp_parentFactor_sum hβ ρ ν A X hz

/-- The exact conclusion is a zero coherent fiber sum. The original labels
may repeat, and unused bucket indices are also allowed. -/
example {D m : ℕ} {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (f : ι → Fin m) (ν : Fin m → ℝ) (hν : Function.Injective ν)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (ckgSourcePlainForm β ρ (ν ∘ f) A X).re = 0 ↔
      ∀ k, parentFactor ρ (∑ a, if f a = k then A a else 0) X = 0 := by
  have hbucket (k : Fin m) :
      frequencyBucket f A k = ∑ a, if f a = k then A a else 0 := by
    unfold frequencyBucket
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = k <;> simp [h]
  simpa only [hbucket] using
    ckgSourcePlainForm_re_eq_zero_iff_pushforward hβ f ν hν ρ A X

/-- Two distinct labels at the same frequency contribute their sum, even
when neither labelled first-order factor is known to vanish. -/
example {D : ℕ} {β : ℝ} (hβ : 0 < β) (ω : ℝ)
    (ρ B C X : Matrix (Fin D) (Fin D) ℂ) :
    (ckgSourcePlainForm β ρ (fun _ : Fin 2 => ω) ![B, C] X).re = 0 ↔
      parentFactor ρ (B + C) X = 0 := by
  simpa [Fin.sum_univ_succ] using
    ckgSourcePlainForm_re_eq_zero_iff_of_constant hβ ρ ω ![B, C] X

/-- Same-frequency opposite amplitudes cancel exactly in the source form.
This exercises the retained cross terms between two separate labels. -/
example {D : ℕ} {β : ℝ} (hβ : 0 < β) (ω : ℝ)
    (ρ B X : Matrix (Fin D) (Fin D) ℂ) :
    (ckgSourcePlainForm β ρ (fun _ : Fin 2 => ω) ![B, -B] X).re = 0 := by
  apply (ckgSourcePlainForm_re_eq_zero_iff_of_constant hβ ρ ω ![B, -B] X).mpr
  simp [Fin.sum_univ_succ, parentFactor_zero]

/-- The actual full matrix-unit labels reconstruct the original proposal.
All energy degeneracies and repeated Bohr differences are permitted. -/
example {D : ℕ} {β : ℝ} (hβ : 0 < β) (lam : Fin D → ℝ)
    (A X : Matrix (Fin D) (Fin D) ℂ)
    (hz : (ckgSourcePlainForm β (gibbsDiag lam β) (fullNu lam)
      (fullTransition A) X).re = 0) :
    parentFactor (gibbsDiag lam β) A X = 0 := by
  have h := ckgSourcePlainForm_re_eq_zero_imp_parentFactor_sum hβ
    (gibbsDiag lam β) (fullNu lam) (fullTransition A) X hz
  simpa only [fullTransition_sum] using h

end GibbsFrequencyGroupingRegression
