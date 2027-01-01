/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.FormOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The closed self-adjoint graph and the exact physical group generator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- The physical Hamiltonian graph is exactly the norm closure
of its restriction to Schwartz space. -/
theorem closed_graph :
    Applied d z w ↔ (z,w) ∈ closure (range (fun f : Wave 1 =>
      (inclusion 1 f,inclusion 1 (energyOp d f)))) := by
  constructor
  · exact fun h => h.transfer (fun a b => (a,b) ∈ closure (range (fun f : Wave 1 =>
      (inclusion 1 f,inclusion 1 (energyOp d f))))) isClosed_closure
        (fun f => subset_closure ⟨f,rfl⟩)
  intro h f
  let S := {y : Hilbert 1 × Hilbert 1 | inner ℂ y.2 (inclusion 1 f) =
    inner ℂ y.1 (inclusion 1 (energyOp d f))}
  have hc : IsClosed S := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)
  refine closure_minimal ?_ hc h
  rintro _ ⟨g,rfl⟩
  exact energy_symmetric d g f

/-- The closed graph equals its adjoint graph in the ambient
physical space. This gives self-adjointness by the defining
inner product criterion. -/
theorem adjoint_graph :
    Applied d z w ↔ ∀ u v, Applied d u v → inner ℂ w u = inner ℂ z v := by
  constructor
  · intro h u v hu
    exact hu.transfer (fun a b => inner ℂ w a = inner ℂ z b)
      (isClosed_eq (continuous_const.inner continuous_fst)
        (continuous_const.inner continuous_snd)) h
  exact fun h f => h _ _ (domain d f)

/-- The bounded approximation velocities converge on the
entire graph, with the physical factor of one half. -/
theorem Applied.velocity (h : Applied d z w) :
    Tendsto (fun n => (approximation d n).gen z) atTop (𝓝 ((-Complex.I/2) • w)) := by
  have hh (n : ℕ) : partialSum d n z = w - (residual d ^ n) w := by
    apply h.transfer (fun a b => partialSum d n a = b - (residual d ^ n) b)
    · exact isClosed_eq ((partialSum d n).continuous.comp continuous_fst)
        (continuous_snd.sub ((residual d ^ n).continuous.comp continuous_snd))
    exact partial_identity d n
  have hb := (tendsto_const_nhds (x := w)).sub (strong_decay d w)
  rw [sub_zero] at hb
  change Tendsto (fun n => (-Complex.I/2) • partialSum d n z) _ _
  simp only [hh]
  exact hb.const_smul _

/-- Exact characterization of the generator domain of the
constructed unitary group. Both implications hold on the
ambient L² space. -/
theorem generator_graph :
    Applied d z w ↔ HasDerivAt (fun t => evolution d t z) ((-Complex.I/2) • w) 0 := by
  refine ⟨fun h => ?_,fun hh => image_pair (solves d) hh⟩
  obtain ⟨V,hv,hl⟩ := existence d
  rw [agree hv (solves d)] at hl
  exact limit_derivative (compatible d z) h.velocity (fun t => hl t z) ((solves d).1 _)

/-- Full graph invariance and intertwining under the physical
unitary evolution. -/
theorem Applied.evolve (h : Applied d z w) (t : ℝ) :
    Applied d (evolution d t z) (evolution d t w) := by
  intro g
  apply h.transfer (fun a b => inner ℂ (evolution d t b) (inclusion 1 g) =
    inner ℂ (evolution d t a) (inclusion 1 (energyOp d g)))
  · exact isClosed_eq (((evolution d t).continuous.comp continuous_snd).inner continuous_const)
      (((evolution d t).continuous.comp continuous_fst).inner continuous_const)
  exact fun f => transported d f t g

/-- Conservation of the actual operator pairing on the whole
generator domain. -/
theorem Applied.conserve (h : Applied d z w) (t : ℝ) :
    Applied d (evolution d t z) (evolution d t w) ∧
      mean (evolution d t z) (evolution d t w) = mean z w :=
  ⟨h.evolve t,by rw [mean,LinearIsometryEquiv.inner_map_map,mean]⟩

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
