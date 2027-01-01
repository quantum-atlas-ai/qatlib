/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.NormLimit
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinguishing step operators and treating the missing target

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

variable [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
variable {M : I → Bool} {ψ : QState I}

/-- On a marked basis input the whole step moves a start label to the
newly assigned hit label with no residual reflection. -/
theorem hit_basis (R : Record q C) (k : Fin q) (ψ : QState I) {i : I} (h : M i = true) :
    step R k M ψ *ᵥ pack R.start (Ket i) = pack (R.hit k) (Ket i) := by
  have h₀ : keep M false (Ket i) = 0 := by
    funext j
    by_cases he : j = i
    · subst j
      simp [keep,h]
    · simp [keep,Ket,he]
  have h₁ : keep M true (Ket i) = Ket i := by
    funext j
    by_cases he : j = i
    · subst j
      simp [keep,h]
    · simp [keep,Ket,he]
  rw [fork,advance,h₀,mulVec_zero,h₁]
  have hz : pack R.start (0 : QState I) = 0 := by ext; simp [pack]
  rw [hz,zero_add]

/-- Different labels make the complete iteration matrices distinct whenever
there is at least one marked basis state. -/
theorem changing (R : Record q C) (ψ : QState I) {i : I} (h : M i = true) :
    Function.Injective fun k => step R k M ψ := by
  intro k j e
  have hh := congrArg (fun U => (U *ᵥ pack R.start (Ket i)) (R.hit k,i)) e
  by_contra hne
  have hkj : R.hit k ≠ R.hit j := fun g => hne (R.distinct g)
  simp only [hit_basis R _ ψ h] at hh
  simp [pack,hkj,Ket] at hh

/-- With no initial target amplitude the residual mass stays exactly one. -/
theorem inaccessible (h : Normalized ψ) (hf : mass M true ψ = 0) (q : ℕ) :
    total (live M ψ q) = 1 := by
  cases q with
  | zero => exact h
  | succ q => simp [survival M h,missed M h,gain,hf]

/-- If the prepared input has no marked amplitude, it is itself fixed by
one measurement-conditioned step, even when the marked set is nonempty. -/
theorem fixed_input (h : Normalized ψ) (hf : mass M true ψ = 0) :
    advance M ψ ψ = ψ := by
  have he : keep M false ψ + keep M true ψ = ψ := by
    funext i
    cases hi : M i <;> simp [keep,hi]
  rw [null_mass hf,add_zero] at he
  rw [image M h,null_mass hf,he]
  simp [gain,hf]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
