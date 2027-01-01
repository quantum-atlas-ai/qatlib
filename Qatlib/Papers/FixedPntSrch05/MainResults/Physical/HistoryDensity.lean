/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Rays
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DeferredLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discarding a history retains a quantum mixture rather than a coherent sum

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

open PolymorphicPartialTrace Deferred
variable {C : Type} [Fintype C] [DecidableEq C]

/-- The mixed state with no postselection and the flag inaccessible. -/
def density (M : I → Bool) (ψ : QState I) (q : ℕ) :=
  (∑ j ∈ Finset.range q, outerProduct (halt M ψ j)) + outerProduct (live M ψ q)

/-- Equality of the whole reduced density matrix, including off-diagonal
entries, for the measured process and any of our deferred realizations. -/
theorem traced (R : Record q C) (M : I → Bool) (ψ : QState I) :
    let v := circuit R M ψ q *ᵥ pack R.start ψ
    partialTraceLeft (outerProduct v) = density M ψ q := by
  let g (a : C) := outerProduct (branch R M ψ a)
  have hz (a : C) (ha : a ∉ Set.range (label R)) : g a = 0 := by
    ext i j
    simp [g,unused R M ψ a ha,outerProduct]
  have he : (∑ a, g a) = density M ψ q := by
    rw [← Fintype.sum_of_injective (label R) (injective R)
      (fun o => g (label R o)) g hz (fun _ => rfl),Fintype.sum_option]
    simp only [g,label,recorded,remaining,density]
    rw [Fin.sum_univ_eq_sum_range (fun j => outerProduct (halt M ψ j)),add_comm]
  rw [← he]
  ext i j
  rw [Matrix.sum_apply]
  rfl

/-- Every verified branch contributes a multiple of the same rank-one density. -/
theorem verified_term (h : Normalized ψ) (hp : 0 < mass M true ψ) (j : ℕ) :
    outerProduct (halt M ψ j) =
      (total (halt M ψ j) : ℂ) • outerProduct (direction M true ψ) := by
  obtain ⟨a,ha⟩ := stopped_ray M h j
  rw [ha,ray_density (unit_direction hp)]

/-- At positive depth there are only two pure directions in the mixture,
one with the total exit mass and one with the full unobserved mass. -/
theorem mixture (h : Normalized ψ) (hp : 0 < mass M true ψ)
    (hd : 0 < mass M false ψ) (q : ℕ) :
    density M ψ (q+1) =
      (exits M ψ (q+1) : ℂ) • outerProduct (direction M true ψ) +
      (total (live M ψ (q+1)) : ℂ) • outerProduct (post M ψ) := by
  rw [density,exits,Complex.ofReal_sum,Finset.sum_smul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => verified_term h hp j
  · rw [survivor M h,ray_density (post_unit h hd)]

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
