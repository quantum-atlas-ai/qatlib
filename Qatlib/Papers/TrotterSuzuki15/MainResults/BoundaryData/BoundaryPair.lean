/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Reflected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boundary pair in physical configuration space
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


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


variable {f g : ℝ → ℂ}

/-- Realize a square integrable scalar wave in the original
physical Hilbert space by the reflected coordinate isometry. -/
def state (hf : MemLp f 2 volume) : Hilbert 1 :=
  (hf.comp_measurePreserving reflected.measurePreserving).toLp (f ∘ reflected)

/-- The concrete representative is the imported function
almost everywhere in the physical measure. -/
theorem state_ae (hf : MemLp f 2 volume) :
    state hf =ᵐ[volume] (f ∘ reflected) :=
  (hf.comp_measurePreserving reflected.measurePreserving).coeFn_toLp

/-- Reflection carries the pairing without a Jacobian factor. -/
theorem state_pair (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℂ (state hf) (state hg) = pairing f g := by
  rw [MeasureTheory.L2.inner_def,pairing,
    ← reflected.measurePreserving.integral_comp reflected.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [state_ae hf,state_ae hg] with x hx hy
  rw [hx,hy]
  rfl

/-- Reflecting the restricted test returns the original
Schwartz vector in ordinary L². -/
theorem state_test (u : Wave 1) : state ((test u).memLp 2 volume) = inclusion 1 u := by
  apply Lp.ext
  filter_upwards [state_ae ((test u).memLp 2 volume),inclusion_ae u] with x hx hy
  rw [hx,hy,Function.comp_apply,test_apply,reflected.symm_apply_apply]

/-- Pairing against physical test vectors reduces to the
ordinary scalar calculation on the reflected line. -/
theorem test_pair (hf : MemLp f 2 volume) (u : Wave 1) :
    inner ℂ (state hf) (inclusion 1 u) = pairing f (test u) := by
  rw [← state_test,state_pair]

/-- The outgoing state and its differential image solve the
weak physical Hamiltonian equation against every Schwartz test. -/
theorem weak_energy (ha : 1/2 < a) (h : 4*a = (q:ℝ)) (ho : Odd q) (u : Wave 1) :
    inner ℂ (state (outgoing_mem ha)) (inclusion 1 (energy q u)) =
      inner ℂ (state (image_mem ha h)) (inclusion 1 u) := by
  have hi : MemLp (image q (test u)) 2 volume := by
    rw [test_image ho]
    exact (test _).memLp _ _
  have he := green ha h ((test u).smooth ⊤) ((test u).memLp _ _) hi
    (current_zero (by linarith) h (test u))
  rw [test_image ho,sub_eq_zero] at he
  rw [test_pair,test_pair,he]

/-- In the physical inner product this graph pair still
has the nonzero current computed on the reflected line. -/
theorem physical_imbalance (ha : 1/2 < a) (h : 4*a = (q:ℝ)) :
    let u := state (outgoing_mem ha)
    let v := state (image_mem ha h)
    inner ℂ u v - inner ℂ v u = -2*Complex.I := by
  dsimp only
  rw [state_pair,state_pair]
  exact imbalance ha h

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
