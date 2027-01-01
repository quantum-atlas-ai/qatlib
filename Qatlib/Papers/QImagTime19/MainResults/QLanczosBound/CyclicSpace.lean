/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.FilterSpectrum

/-!
# Equality of the full classical and imaginary-time orbits

The finite-degree limit and the complete cyclic space are distinct
statements. For Hermitian H and nonzero τ the complete space is
unchanged, even at a fixed step size. The finite trial spaces agree
when their length reaches the rank of the orbit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.CyclicSpace

open Matrix
open scoped Matrix.Norms.L2Operator
open Pencil Trajectory EvenTable
open FilterScale (filterOp)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι} {m : ℕ}
open Module KrylovSpace KrylovStability

/-- Span of the unrestricted orbit, with no truncation in the power index. -/
def orbit (A : Matrix ι ι ℂ) (ψ : State ι) : Submodule ℂ (State ι) :=
  Submodule.span ℂ (Set.range (power A ψ))

/-- The complete orbit is invariant under its generating matrix. -/
theorem invariant (A : Matrix ι ι ℂ) (ψ : State ι) : Stable A (orbit A ψ) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,rfl⟩ := h
    rw [← power_succ]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The orbit is the least invariant subspace containing the initial state. -/
theorem minimal {S : Submodule ℂ (State ι)} (hs : Stable H S) (hx : ψ ∈ S) :
    orbit H ψ ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact power_mem hs hx j

/-- Every starting vector belongs to its cyclic subspace. -/
theorem start (A : Matrix ι ι ℂ) (ψ : State ι) : ψ ∈ orbit A ψ := by
  have h : power A ψ 0 ∈ orbit A ψ := Submodule.subset_span (Set.mem_range_self _)
  rwa [power_zero] at h

/-- For nonzero τ, the complete orbit from the QLanczos generator equals
the full H-orbit. The initial vector may have zero spectral weights. -/
theorem complete (hH : H.IsHermitian) {τ : ℝ} (hτ : τ ≠ 0) (ψ : State ι) :
    orbit (filterOp H (2*τ)) ψ = orbit H ψ := by
  apply le_antisymm
  · exact minimal (fun _ h => exp_mem (invariant H ψ) h _) (start H ψ)
  · exact minimal (FilterSpectrum.stable_backward hH (mul_ne_zero two_ne_zero hτ)
      (invariant _ ψ)) (start _ ψ)

/-- A finite space is the full orbit as soon as it is invariant. -/
theorem stabilized (A : Matrix ι ι ℂ) {ψ : State ι} (h : Stable A (space A ψ m)) :
    space A ψ m = orbit A ψ :=
  le_antisymm (le_of_powers fun _ _ => Submodule.subset_span (Set.mem_range_self _))
    (minimal h (initial _ _ _))

private theorem finite_eq (hψ : ψ ≠ 0) {A : Matrix ι ι ℂ}
    (h : finrank ℂ (orbit A ψ) ≤ m+1) : space A ψ m = orbit A ψ := by
  by_cases hi : LinearIndependent ℂ (powers A ψ m)
  · have hs : space A ψ m ≤ orbit A ψ :=
      le_of_powers fun _ _ => Submodule.subset_span (Set.mem_range_self _)
    apply Submodule.eq_of_le_of_finrank_eq hs
    have he : finrank ℂ (space A ψ m) = m+1 :=
      (finrank_span_eq_card hi).trans (Fintype.card_fin _)
    exact le_antisymm (Submodule.finrank_mono hs) (h.trans_eq he.symm)
  exact stabilized A (stable_of_dependent hψ hi)

/-- Covering the rank of the cyclic space suffices for finite equality.
No lower bound on the gaps between distinct eigenvalues is required. -/
theorem at_rank (hH : H.IsHermitian) {τ : ℝ} (hτ : τ ≠ 0) (hψ : ψ ≠ 0)
    (hm : finrank ℂ (orbit H ψ) ≤ m+1) :
    trialSpace (columns H τ ψ m) = space H ψ m := by
  have hd : finrank ℂ (orbit (filterOp H (2*τ)) ψ) ≤ m+1 := by
    rwa [complete hH hτ]
  rw [qlanczos_eq H hτ hψ,change_generator H ψ hτ,finite_eq hψ hd,
    complete hH hτ,finite_eq hψ hm]

/-- In particular, after at least as many retained columns as the physical
dimension, the two finite spaces are already identical. -/
theorem at_dimension (hH : H.IsHermitian) {τ : ℝ} (hτ : τ ≠ 0) (hψ : ψ ≠ 0)
    (hm : Fintype.card ι ≤ m+1) :
    trialSpace (columns H τ ψ m) = space H ψ m := by
  apply at_rank hH hτ hψ
  exact (orbit H ψ).finrank_le.trans (finrank_euclideanSpace.trans_le hm)

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.CyclicSpace
