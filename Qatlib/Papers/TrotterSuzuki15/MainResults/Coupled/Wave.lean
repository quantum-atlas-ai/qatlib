/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Model
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical Schwartz domain and its L² completion in M variables
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory


/-- Configuration space of M modes, with its Euclidean metric
and ordinary Lebesgue measure. -/
abbrev Configuration (M : ℕ) := EuclideanSpace ℝ (Fin M)

/-- The ambient physical Hilbert space L² of M real variables. -/
abbrev Hilbert (M : ℕ) := Lp ℂ 2 (volume : Measure (Configuration M))

/-- The invariant domain consists of all complex Schwartz functions.
It carries the induced Hilbert norm used in the evolution equations. -/
def Wave (M : ℕ) := SchwartzMap (Configuration M) ℂ

variable {M : ℕ}

instance : AddCommGroup (Wave M) := inferInstanceAs (AddCommGroup (SchwartzMap (Configuration M) ℂ))
instance : Module ℂ (Wave M) := inferInstanceAs (Module ℂ (SchwartzMap (Configuration M) ℂ))
instance : FunLike (Wave M) (Configuration M) ℂ :=
  inferInstanceAs (FunLike (SchwartzMap (Configuration M) ℂ) (Configuration M) ℂ)

/-- Pointwise equality suffices for equality of the actual
smooth wave functions on the domain. -/
theorem Wave.ext {f g : Wave M} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

/-- Use a wave function as a Schwartz function with its original
smooth structure, for differentiation and Fourier transformation. -/
def Wave.raw (f : Wave M) : SchwartzMap (Configuration M) ℂ := f

/-- Canonical inclusion into the ordinary space of square-integrable
functions modulo almost-everywhere equality. -/
def inclusion (M : ℕ) : Wave M →ₗ[ℂ] Hilbert M :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Configuration M))).toLinearMap

/-- The inclusion is injective on Schwartz functions. -/
theorem injective (M : ℕ) : Function.Injective (inclusion M) :=
  SchwartzMap.injective_toLp 2 (volume : Measure (Configuration M))

instance : NormedAddCommGroup (Wave M) :=
  NormedAddCommGroup.induced (Wave M) _ (inclusion M) (injective M)

instance : InnerProductSpace ℂ (Wave M) := InnerProductSpace.induced (inclusion M)

/-- The Hilbert norm of a domain vector is precisely the L² norm. -/
theorem norm_wave (f : Wave M) : ‖f‖ = ‖inclusion M f‖ := rfl

/-- The physical inclusion agrees with the pointwise representative
almost everywhere on the entire configuration space. -/
theorem inclusion_ae (f : Wave M) :
    inclusion M f =ᵐ[volume] (f : Configuration M → ℂ) :=
  f.raw.coeFn_toLp 2 (volume : Measure (Configuration M))

/-- The invariant domain is dense in the actual M-mode L² space. -/
theorem dense (M : ℕ) : DenseRange (inclusion M) :=
  SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure (Configuration M))) (by norm_num)

/-- Unitary identification of the domain completion with the
standard Schrödinger space, without restricting the input states. -/
def identify (M : ℕ) : Completion (Wave M) ≃ₗᵢ[ℂ] Hilbert M :=
  (LinearEquiv.refl ℂ (Wave M)).extendOfIsometry
    Completion.toComplₗᵢ.toLinearMap (inclusion M) Completion.denseRange_coe (dense M)
    (fun v => (Completion.norm_coe v).symm)

/-- The identification extends the original Schwartz inclusion. -/
theorem identify_coe (v : Wave M) : identify M (v : Completion (Wave M)) = inclusion M v :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ v

/-- Pointwise domination implies domination in the inherited
Hilbert norm. -/
theorem Wave.mono {f g : Wave M} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ := by
  rw [norm_wave,norm_wave g]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [inclusion_ae f,inclusion_ae g] with x hf hg
  rw [hf,hg]
  exact h x

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
