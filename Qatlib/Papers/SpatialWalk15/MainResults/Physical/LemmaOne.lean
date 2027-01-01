/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Uniform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Search lemma along arbitrary families of finite state spaces

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


open Asymptotics

/-- Lemma 1 with the stated quantifier over the tuning, actual unitary
evolution, a bounded correction, two-sided time bounds and a vanishing
probability deficit. All spaces and marked states may depend on the index. -/
theorem lemma_one {ι : Type*} {l : Filter ι} {I : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (F : ∀ i, Matrix (I i) (I i) ℂ) (u v : ∀ i, EuclideanSpace ℂ (I i))
    (e : ι → ℝ) (hc : 0 ≤ c) (he : Tendsto e l (𝓝 0))
    (hf : ∀ᶠ i in l, Gap (F i) (u i) c ∧ ‖v i‖ = 1 ∧
      ‖⟪u i,v i⟫_ℂ‖ = e i ∧ 0 < e i) :
    ∃ r t d : ι → ℝ, r =O[l] (fun _ => (1:ℝ)) ∧
      t =Θ[l] (fun i => (e i)⁻¹) ∧ d =o[l] (fun _ => (1:ℝ)) ∧
      ∀ᶠ i in l, ∀ σ : ℝ, |σ| = 1 →
        floorProb c - d i ≤ searchProb (F i) (u i) (v i) (1+r i) (t i) σ := by
  have ha : ∀ᶠ i in l, ∃ a t : ℝ, 1/(1+c) ≤ a ∧ a ≤ 1/(1-c) ∧ Real.pi/2 ≤ e i*t ∧
      e i*t ≤ Real.pi/(1-c) ∧ ∀ σ : ℝ, |σ| = 1 →
        floorProb c - readCost c*e i ≤ searchProb (F i) (u i) (v i) a t σ := by
    filter_upwards [hf,he.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi hn
    exact hi.1.search hi.2.1 hi.2.2.1 hi.2.2.2 hn
  obtain ⟨a,t,ht⟩ := choose_schedule ha
  refine ⟨fun i => a i - 1,t,fun i => readCost c*e i,
    bounded_shift hc (ht.mono fun i hi => ⟨hi.1,hi.2.1⟩),?_,?_,?_⟩
  · refine inverse_clock (b := Real.pi/(1-c)) ?_
    filter_upwards [hf,ht] with i hi hh
    exact ⟨hi.2.2.2,hh.2.2.1,hh.2.2.2.1⟩
  · exact (isLittleO_one_iff ℝ).mpr (by simpa using he.const_mul (readCost c))
  filter_upwards [ht] with i hi
  rw [add_sub_cancel]
  exact hi.2.2.2.2

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
