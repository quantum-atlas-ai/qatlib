/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Short
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Triple
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Durations
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A signed six-pulse foundation for the two commuting sectors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- Local products in the two physical directions at an arbitrary
frequency squared. The first and last durations agree. -/
def sector (g h : Flow D) (a t : ℝ) :=
  g.act (outer a t) * (h.act (sine a t) * g.act (outer a t))

variable {g h : Flow D} {X P Y : Operator D} {S : Set (Operator D)} {m n : ℕ}

/-- The normalized three-shear product solves the actual
Schrödinger equation on this interval, including its phase. -/
theorem Oscillator.solution (H : Oscillator g.gen h.gen) {a : ℝ} (ha : a ≤ 3) :
    Short (sector g h a) (h.gen + a • g.gen) := by
  constructor
  · apply LinearIsometryEquiv.ext
    intro v
    simp only [sector,outer_zero,(clock_zero a).2,LinearIsometryEquiv.coe_mul,
      Function.comp_apply,g.zero,h.zero,LinearIsometryEquiv.coe_one,id_eq]
  intro t ht
  have hu := outer_derivative ha ht
  have hv := (clock_derivative a t).1
  have hh := pulse_product g hu (pulse_product h hv (pulse_along g hu))
  obtain ⟨h₁,h₂,h₃⟩ := scalar_relations ha ht
  rw [H.generator h₁ h₂ h₃] at hh
  exact hh

/-- The two outer shears are charged separately. -/
theorem sector_cost (hg : ∀ t, Written S m (g.act t)) (hh : ∀ t, Written S n (h.act t))
    (a t : ℝ) : Written S (m+n+m) (sector g h a t) := by
  rw [Nat.add_assoc]
  exact (hg _).mul ((hh _).mul (hg _))

/-- Commutation with the two physical generators implies
commutation with every local product, in either direction of time. -/
theorem sector_fixed (hy : Skew Y) (hx : ad g.gen Y = 0) (hp : ad h.gen Y = 0)
    (a t : ℝ) (v : D) : sector g h a t (Y v) = Y (sector g h a t v) := by
  simp only [sector,LinearIsometryEquiv.coe_mul,Function.comp_apply,
    intertwined hy hx,intertwined hy hp]

/-- If two primitive directions can be synthesized at all signed
durations, the oscillator path has a uniform finite realization. -/
theorem Oscillator.build_short (H : Oscillator X P) (hx : Builds S m X) (hp : Builds S n P)
    {a : ℝ} (ha : a ≤ 3) :
    ∃ W : ℝ → Gate D, Short W (P+a • X) ∧ (∀ t, Written S (m+n+m) (W t)) ∧
      ∀ B : Operator D, Skew B → ad X B = 0 → ad P B = 0 →
        ∀ t v, W t (B v) = B (W t v) := by
  obtain ⟨g,rfl,hg⟩ := hx
  obtain ⟨h,rfl,hh⟩ := hp
  exact ⟨sector g h a,H.solution ha,sector_cost hg hh a,
    fun _ hb hX hP => sector_fixed hb hX hP a⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
