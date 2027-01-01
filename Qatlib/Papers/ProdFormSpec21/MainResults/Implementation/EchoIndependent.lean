/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complex linear independence of every ungrouped term

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- Test a linear relation after subtracting the diagonal value at the vacuum. -/
theorem relation {g : Tag a → ℂ} (hg : ∑ w, g w • term ρ w = 0)
    (S : Finset (Fin (size a))) :
    (∑ w : Tag a, g w * (if leaves w ⊆ S then (coefficient w:ℂ) else 0)) = 0 := by
  have h := congrArg (fun A : Matrix (Fin D) (Fin D) ℂ =>
    A (probe ρ ∅) (probe ρ ∅) - A (probe ρ S) (probe ρ S)) hg
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,
    ← mul_sub,response,Matrix.zero_apply,sub_zero] using h

/-- A singleton probe recovers the coefficient of a one-leaf term, including the first. -/
theorem read_one {g : Tag a → ℂ} (hg : ∑ w, g w • term ρ w = 0) (j : Fin (size a)) :
    g (.inr (some j)) = 0 := by
  have h := relation hg {j}
  rw [Finset.sum_eq_single (.inr (some j))] at h
  · have hw : (weight j:ℂ) ≠ 0 := by exact_mod_cast (weight_bounds j).1.ne'
    simpa [leaves,coefficient,hw] using h
  · rintro (⟨b,p⟩|(_|i)) _ hn
    · have hs : ¬ tags b p ⊆ {j} := by
        intro he
        have hc := Finset.card_le_card he
        rw [tags_card,Finset.card_singleton] at hc
        omega
      simp [leaves,hs]
    · simp [coefficient]
    have hi : i ≠ j := fun he => hn (by rw [he])
    simp [leaves,hi]
  · simp

/-- With the singletons removed, the three-leaf tests recover all the drives. -/
theorem read_three {g : Tag a → ℂ} (hg : ∑ w, g w • term ρ w = 0)
    (b : Bool) (p : Triple a) : g (.inl (b,p)) = 0 := by
  have h := relation hg (tags b p)
  rw [Finset.sum_eq_single (.inl (b,p))] at h
  · have hw : (charge (size a) (a^3):ℂ) ≠ 0 := by
      exact_mod_cast (charge_bounds (size a) (a^3)).1.ne'
    simpa [leaves,coefficient,hw] using h
  · rintro (⟨c,q⟩|(_|i)) _ hn
    · have hs : ¬ tags c q ⊆ tags b p := by
        intro he
        obtain ⟨rfl,rfl⟩ := tags_subset.mp he
        exact hn rfl
      simp [leaves,hs]
    · simp [coefficient]
    simp [read_one hg i]
  · simp

/-- The large banks are neither repeated nor linearly redundant terms. -/
theorem independent (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    LinearIndependent ℂ (term ρ) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg w => ?_
  rcases w with (⟨b,p⟩|(_|i))
  · exact read_three hg b p
  · have h := hg
    rw [Finset.sum_eq_single (.inr none)] at h
    · have hx := congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => A (top ρ) (top ρ)) h
      simpa [Matrix.smul_apply,term,field,data_entry,top,Star.sign,cell] using hx
    · rintro (⟨b,p⟩|(_|i)) _ hn
      · rw [read_three hg b p,zero_smul]
      · exact (hn rfl).elim
      rw [read_one hg i,zero_smul]
    · simp
  exact read_one hg i

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
