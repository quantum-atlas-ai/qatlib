/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Directions
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completing a nonclosed range by orthonormal directions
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


/-- An orthonormal complement family for a possibly nonclosed
range. Its union with the original range is total. -/
def Fills (A : D →ₗ[ℂ] H₁) (e : ι → H₁) :=
  Orthonormal ℂ e ∧ (∀ x i, inner ℂ (A x) (e i) = 0) ∧
  ∀ z : H₁, (∀ x, inner ℂ (A x) z = 0) → (∀ i, inner ℂ (e i) z = 0) → z = 0

/-- Every range in a Hilbert space admits such a family,
even if the orthogonal complement is zero-dimensional. -/
theorem complement [CompleteSpace H₁] (A : D →ₗ[ℂ] H₁) :
    ∃ (ι : Type) (e : ι → H₁), Fills A e := by
  let K := (LinearMap.range A)ᗮ
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ K
  refine ⟨s,fun i => b i,?_,?_,?_⟩
  · exact b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  · exact fun x i => ((LinearMap.range A).mem_orthogonal _).mp (b i).property _
      (LinearMap.mem_range_self _ x)
  intro z hz he
  have hm : z ∈ K := by
    apply ((LinearMap.range A).mem_orthogonal _).mpr
    rintro _ ⟨x,rfl⟩
    exact hz x
  let y : K := ⟨z,hm⟩
  have hy : b.repr y = 0 := by
    ext i
    rw [HilbertBasis.repr_apply_apply]
    exact he i
  have h₀ := b.repr.injective (hy.trans (map_zero b.repr).symm)
  exact congrArg K.subtype h₀

/-- Adjoin finite linear combinations of the complement
directions, keeping the original input and coefficients. -/
def augmented (A : D →ₗ[ℂ] H₁) (e : ι → H₁) : (D × (ι →₀ ℂ)) →ₗ[ℂ] H₁ :=
  A.coprod (Finsupp.linearCombination ℂ e)

/-- The augmented operator has dense range. -/
theorem Fills.dense [CompleteSpace H₁] (h : Fills A e) : DenseRange (augmented A e) := by
  let K := LinearMap.range (augmented A e)
  intro z
  change z ∈ K.topologicalClosure
  rw [← K.orthogonal_orthogonal_eq_closure]
  apply (Kᗮ.mem_orthogonal z).mpr
  intro v hv
  have hh (x : D) (a : ι →₀ ℂ) :
      inner ℂ (A x + Finsupp.linearCombination ℂ e a) v = 0 :=
    (K.mem_orthogonal v).mp hv _ (LinearMap.mem_range_self (augmented A e) (x,a))
  have he : v = 0 := by
    refine h.2.2 _ (fun x => by simpa using hh x 0) fun i => ?_
    simpa using hh 0 (Finsupp.single i 1)
  rw [he,inner_zero_left]

/-- Orthogonality of every finite supplement to the given range. -/
theorem Fills.pair (h : Fills A e) (x : D) (a : ι →₀ ℂ) :
    inner ℂ (A x) (Finsupp.linearCombination ℂ e a) = 0 := by
  simp [Finsupp.linearCombination_apply,Finsupp.inner_sum,inner_smul_right,h.2.1]

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
