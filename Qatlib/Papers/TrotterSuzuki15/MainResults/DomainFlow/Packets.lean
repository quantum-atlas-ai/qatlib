/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Ambient
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The concrete smooth compactly supported domain in complex L²
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- The algebraic common domain of smooth compactly supported
wave functions on the real line. -/
def space : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := fun {_ _} hf hg => ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := fun a _ hf => ⟨hf.1.const_smul a,hf.2.smul_left⟩

/-- Smooth packets with the ambient L² norm. -/
def Packet := ↥space

instance : AddCommGroup Packet := inferInstanceAs (AddCommGroup ↥space)
instance : Module ℂ Packet := inferInstanceAs (Module ℂ ↥space)
instance : FunLike Packet ℝ ℂ where
  coe f := (f : ↥space).val
  coe_injective _ _ h := Subtype.ext h

/-- Equality on the line is equality of packets. -/
@[ext] theorem Packet.ext {f g : Packet} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

/-- Smoothness on the whole line. -/
theorem Packet.smooth (f : Packet) : ContDiff ℝ ∞ f := (f : ↥space).property.1

/-- The packet vanishes outside a compact set. -/
theorem Packet.compact (f : Packet) : HasCompactSupport f := (f : ↥space).property.2

/-- The domain contains the specified compactly supported function. -/
def packet (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Packet :=
  (⟨f,hf,hc⟩ : ↥space)

/-- Smooth compact support implies square integrability. -/
theorem Packet.mem (f : Packet) : MemLp f 2 volume :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.compact

/-- A concrete linear map into the usual L² space of the real line. -/
def embed : Packet →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := f.mem.toLp f
  map_add' := by intro f g; rfl
  map_smul' := by intro a f; rfl

/-- This map is injective because both representatives are continuous. -/
theorem embed_injective : Function.Injective embed := by
  intro f g h
  have he := (MemLp.toLp_eq_toLp_iff f.mem g.mem).mp h
  exact DFunLike.coe_injective (MeasureTheory.Measure.eq_of_ae_eq he f.smooth.continuous
    g.smooth.continuous)

instance : NormedAddCommGroup Packet := NormedAddCommGroup.induced Packet _ embed embed_injective
instance : InnerProductSpace ℂ Packet := InnerProductSpace.induced embed

/-- The value of the concrete L² embedding almost everywhere. -/
theorem embed_ae (f : Packet) : embed f =ᵐ[volume] (f : ℝ → ℂ) :=
  f.mem.coeFn_toLp

/-- Pointwise norm comparisons give Hilbert norm comparisons without
a choice of almost-everywhere representatives. -/
theorem Packet.mono {f g : Packet} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ := by
  change ‖embed f‖ ≤ ‖embed g‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [embed_ae f,embed_ae g] with x hf hg
  rw [hf,hg]
  exact h x

/-- Equality of all pointwise absolute values gives equality of norms. -/
theorem Packet.equal_norm {f g : Packet} (h : ∀ x, ‖f x‖ = ‖g x‖) : ‖f‖ = ‖g‖ :=
  le_antisymm (mono fun x => (h x).le) (mono fun x => (h x).ge)

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
