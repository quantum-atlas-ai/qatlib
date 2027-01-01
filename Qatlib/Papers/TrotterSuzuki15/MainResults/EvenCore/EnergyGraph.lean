/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Simulation
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The true energy graph and its transport by the physical group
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


/-- The graph of twice the even Hamiltonian tested against
the Schwartz domain. The density theorem below shows that
every such pair lies in the closure of the domain graph. -/
def Applied (d : ℕ) (z w : Hilbert 1) :=
  ∀ f : Wave 1, inner ℂ w (inclusion 1 f) = inner ℂ z (inclusion 1 (energyOp d f))

/-- The Schwartz realization satisfies the weak pairing. -/
theorem domain (d : ℕ) (f : Wave 1) :
    Applied d (inclusion 1 f) (inclusion 1 (energyOp d f)) :=
  energy_symmetric d f

/-- The image is uniquely determined even outside the smooth
domain, by density of Schwartz functions. -/
theorem Applied.unique (h : Applied d z v) (h' : Applied d z w) : v = w := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine norm_from_dense (Coupled.Schrodinger.dense 1) le_rfl fun f => ?_
  rw [inner_sub_left,h,h',sub_self,norm_zero,zero_mul]

/-- Every pair in this weak graph is the simultaneous norm
limit of smooth vectors and their polynomial images. -/
theorem Applied.approximate (h : Applied d z w) (he : 0 < ε) :
    ∃ f : Wave 1, dist (inclusion 1 f) z < ε ∧
      dist (inclusion 1 (energyOp d f)) w < ε := by
  let a := fun j : ℕ => if j = 0 then z else w
  have hh : Images d 1 a := by
    intro j hj v
    have hj₀ : j = 0 := by omega
    subst j
    exact h v
  obtain ⟨f,hf⟩ := hh.approximate he
  exact ⟨f,by simpa [a] using hf 0 (by decide),by simpa [a] using hf 1 le_rfl⟩

/-- Closed properties of the Schwartz graph pass to arbitrary
vectors in the physical graph. -/
theorem Applied.transfer (h : Applied d z w) (F : Hilbert 1 → Hilbert 1 → Prop)
    (hc : IsClosed {y : Hilbert 1 × Hilbert 1 | F y.1 y.2})
    (hs : ∀ f : Wave 1, F (inclusion 1 f) (inclusion 1 (energyOp d f))) : F z w := by
  have hh : (z,w) ∈ closure {y : Hilbert 1 × Hilbert 1 | F y.1 y.2} := by
    refine Metric.mem_closure_iff.mpr fun η hη => ?_
    obtain ⟨f,hf,hg⟩ := h.approximate hη
    refine ⟨(inclusion 1 f,inclusion 1 (energyOp d f)),hs f,?_⟩
    rw [dist_comm,Prod.dist_eq]
    exact max_lt hf hg
  rwa [hc.closure_eq] at hh

/-- The true evolution transports the input and its energy
image simultaneously. Neither vector is assumed to stay smooth. -/
theorem transported (d : ℕ) (f : Wave 1) (t : ℝ) :
    Applied d (evolution d t (inclusion 1 f))
      (evolution d t (inclusion 1 (energyOp d f))) := by
  have hd := energy_chain (solves d) f t 0
  simp only [pow_zero,Module.End.one_apply] at hd
  exact image_pair (solves d) hd

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
