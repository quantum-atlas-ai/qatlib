/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Transport
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Lie algebras on a common inner product domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} {H : J → Operator D} {g : Flow D}


/-- A real finite-dimensional Lie algebra of skew generators on
the common domain. Individual elements need not yet be integrated. -/
structure Family (V : Submodule ℝ (Operator D)) : Prop where
  /-- The algebra admits finitely many spanning directions. -/
  finite : V.FG
  /-- Each member is skew in the domain inner product. -/
  skew : ∀ X ∈ V, Skew X
  /-- The commutator of any two members is internal. -/
  bracket : ∀ X ∈ V, ∀ Y ∈ V, ad X Y ∈ V

variable {V : Submodule ℝ (Operator D)} {X Y : Operator D}

/-- To check bracket closure of a real span it suffices to check
the given directions against each other. -/
theorem bracket_span {A : Set (Operator D)}
    (h : ∀ X ∈ A, ∀ Y ∈ A, ad X Y ∈ Submodule.span ℝ A)
    (hx : X ∈ Submodule.span ℝ A) (hy : Y ∈ Submodule.span ℝ A) :
    ad X Y ∈ Submodule.span ℝ A := by
  let W := Submodule.span ℝ A
  have row (B) (hb : B ∈ A) : W ≤ W.comap (ad B) :=
    Submodule.span_le.mpr fun C hc => h B hb C hc
  have col : W ≤ W.comap (ad X) := by
    apply Submodule.span_le.mpr
    intro B hb
    change ad X B ∈ W
    rw [reverse_ad]
    exact W.neg_mem (row B hb hx)
  exact col hy

/-- Every spanning family is stable under the generator of an
actual domain group belonging to the algebra. -/
theorem Family.stable (h : Family V) (hg : g.gen ∈ V) (hh : hull H = V) :
    Stable g H := by
  have hm (i) : H i ∈ V := hh ▸ hull_mem H i
  exact ⟨fun i => h.skew _ (hm i),fun i => hh.symm ▸ h.bracket _ hg _ (hm i)⟩

/-- An actual group with generator inside the algebra transports
the entire algebra into itself. -/
theorem Family.conjugate_mem (h : Family V) (hg : g.gen ∈ V)
    (hy : Y ∈ V) (t : ℝ) : conjugate g t Y ∈ V := by
  obtain ⟨n,H,hh⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h.finite
  have hs := h.stable hg (H := H) hh
  obtain ⟨A,ha⟩ := generator_matrix hs
  rw [← hh] at hy ⊢
  obtain ⟨x,rfl⟩ := represented (H := H) hy
  rw [transport hs ha]
  exact decode_mem _ _

/-- If an operator orbit lies in a real subspace, its infinitesimal
bracket lies there too. Closedness is needed only for a preimage
in finite-dimensional coefficient space. -/
theorem Family.tangent (h : Family V) (hg : g.gen ∈ V) (hy : Y ∈ V)
    (W : Submodule ℝ (Operator D)) (hw : ∀ t, conjugate g t Y ∈ W) :
    ad g.gen Y ∈ W := by
  obtain ⟨n,H,hh⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h.finite
  have hs := h.stable hg (H := H) hh
  obtain ⟨A,ha⟩ := generator_matrix hs
  rw [← hh] at hy
  obtain ⟨x,rfl⟩ := represented (H := H) hy
  let C := W.comap (decode H)
  let f := fun t : ℝ => NormedSpace.exp (t • A) x
  have mem (t : ℝ) : f t ∈ C := by
    change decode H (NormedSpace.exp (t • A) x) ∈ W
    rw [← transport hs ha]
    exact hw t
  have hd : HasDerivAt f (A x) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_apply_eq_self] using! evolve A x 0
  rw [← ha]
  change A x ∈ C
  exact C.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp hd)
    (Eventually.of_forall fun s => C.smul_mem _ (C.sub_mem (mem _) (mem _)))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
