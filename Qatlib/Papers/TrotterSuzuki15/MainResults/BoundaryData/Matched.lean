/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Complement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completing a partial isometry with conjugate defect spaces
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


namespace Cayley
variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {u v w : H₁} {G F : Gate H₁}
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {ι : Type} {A B : D →ₗ[ℂ] H₁} {e f : ι → H₁}


/-- Two isometric maps with complement families indexed by
the same type stay isometric when the families are added. -/
theorem Fills.norm (he : Fills A e) (hf : Fills B f) (hab : ∀ x, ‖B x‖ = ‖A x‖)
    (y : D × (ι →₀ ℂ)) : ‖augmented B f y‖ = ‖augmented A e y‖ := by
  rcases y with ⟨x,a⟩
  have hh : ‖Finsupp.linearCombination ℂ f a‖^2 = ‖Finsupp.linearCombination ℂ e a‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
      hf.1.inner_finsupp_eq_sum_left,he.1.inner_finsupp_eq_sum_left]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq,sq]
  exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hf.pair x a)).trans
    ((show ‖B x‖*‖B x‖ + ‖Finsupp.linearCombination ℂ f a‖*‖Finsupp.linearCombination ℂ f a‖ =
      ‖A x‖*‖A x‖ + ‖Finsupp.linearCombination ℂ e a‖*‖Finsupp.linearCombination ℂ e a‖
      by rw [hab,← sq (‖Finsupp.linearCombination ℂ f a‖),hh,sq]).trans
      (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (he.pair x a)).symm)

/-- A matching of the two orthonormal complements completes
the original partial isometry to a unitary operator. -/
theorem Fills.extend [CompleteSpace H₁] (he : Fills A e) (hf : Fills B f)
    (hab : ∀ x, ‖B x‖ = ‖A x‖) :
    ∃ G : Gate H₁, ∀ x, G (A x) = B x := by
  let E := LinearEquiv.refl ℂ (D × (ι →₀ ℂ))
  let G := E.extendOfIsometry _ _ he.dense hf.dense (he.norm hf hab)
  refine ⟨G,fun x => ?_⟩
  have hh : G (augmented A e (x,0)) = augmented B f (x,0) :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _
  simpa only [augmented,LinearMap.coprod_apply,map_zero,add_zero] using hh

/-- A conjugation taking each range to the negative of the
other matches their orthogonal complements. No choice of a
finite dimension for those complements is needed. -/
theorem Fills.mirror (he : Fills A e) {J : H₁ → H₁}
    (hJ : ∀ u v, inner ℂ (J u) (J v) = inner ℂ v u)
    (hi : Function.Involutive J)
    (ha : ∀ x, ∃ y, J (A x) = -B y)
    (hb : ∀ y, ∃ x, J (A x) = -B y) : Fills B (fun i => J (e i)) := by
  constructor
  · classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [hJ,orthonormal_iff_ite.mp he.1,eq_comm (a := j) (b := i)]
  constructor
  · intro y i
    obtain ⟨x,hx⟩ := hb y
    have hz := hJ (A x) (e i)
    rw [hx,inner_neg_left,← inner_conj_symm (e i) (A x),he.2.1,map_zero] at hz
    exact neg_eq_zero.mp hz
  intro w hw hh
  have hw₀ : J w = 0 := by
    refine he.2.2 _ (fun x => ?_) fun i => ?_
    · obtain ⟨y,hy⟩ := ha x
      have heq := hJ (J w) (A x)
      rw [hi,hy,inner_neg_right,← inner_conj_symm w (B y),hw,map_zero,neg_zero] at heq
      exact heq.symm
    have hz := hJ (J w) (e i)
    rw [hi,← inner_conj_symm w (J (e i)),hh,map_zero] at hz
    exact hz.symm
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← hJ,hw₀,inner_zero_left]

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
