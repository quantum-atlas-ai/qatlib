/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BandTrials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the two lowest levels without assuming simplicity

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- The phase-adjusted vector recovered from any trial within the
isolated band. -/
theorem Quasimode.recover (h : Quasimode H v a b η) (hh : H.IsHermitian) (i : V)
    (hc : 0 < c) (he : ∀ j, j ≠ i → c ≤ |hh.eigenvalues j-a|) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ‖v - q • hh.eigenvectorBasis i‖ ≤ 2*(b+η/c) := by
  obtain ⟨hv,x,hx,hr⟩ := h
  exact isolated_ray hh i hc he hv hx hr

/-- A complete diagonalization of the actual Hamiltonian, distinguishing
the bottom two indices, identifying the signs in the printed vectors,
and separating every remaining level from the center. -/
def Resolved (H : Matrix V V ℂ) (u v : EuclideanSpace ℂ V) (d a b η : ℝ) :=
  ∃ (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (E : V → ℝ) (i j : V),
    (∀ k, op H (e k) = (E k:ℂ) • e k) ∧ SplitAt (fun k => E k-d) i j a (η*a) ∧
    (∃ q : ℂ, ‖q‖ = 1 ∧ ‖u - q • e i‖ ≤ 2*(b+η)) ∧
    (∃ q : ℂ, ‖q‖ = 1 ∧ ‖v - q • e j‖ ≤ 2*(b+η))

/-- Restore the common energy shift in the low-mode calculation. -/
theorem resolve_pair [Nonempty V] (hh : H.IsHermitian) (hf : shifted A d = H)
    (hc : (Finset.univ.filter (fun i => hh.eigenvalues i ≤ 1/8)).card ≤ 2)
    (hu : Quasimode H u (-a) b (η*a)) (hv : Quasimode H v a b (η*a))
    (ha : 0 < a) (hl : a ≤ 1/16) (hb : b ≤ 1/2) (he : η ≤ 1/4) :
    Resolved A u v d a b η := by
  obtain ⟨i,hi⟩ := hu.detect hh hb
  obtain ⟨j,hj⟩ := hv.detect hh hb
  have hn : 2*(η*a) ≤ a/2 := by nlinarith
  have hs := split_at _ hc hi hj ha hl hn
  have hm := hs.others ha hl hn
  have hx := hu.recover hh i ha hm.1
  have hy := hv.recover hh j ha hm.2
  rw [mul_div_cancel_right₀ _ ha.ne'] at hx hy
  refine ⟨hh.eigenvectorBasis,fun k => hh.eigenvalues k+d,i,j,?_,?_,hx,hy⟩
  · intro k
    have ht : op (shifted A d) (hh.eigenvectorBasis k) =
        (hh.eigenvalues k:ℂ) • hh.eigenvectorBasis k := by
      rw [hf]
      exact basis_level hh k
    rw [shifted_eval] at ht
    rw [Complex.ofReal_add,add_smul,← ht,sub_add_cancel]
  simpa only [add_sub_cancel_right] using hs

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
