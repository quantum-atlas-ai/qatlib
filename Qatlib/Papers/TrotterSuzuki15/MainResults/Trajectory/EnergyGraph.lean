/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Levels
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.NumberInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closed-graph transport of the energy comparison and Markov's inequality
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open scoped InnerProductSpace

/-- Graph closure of the even polynomial Hamiltonian on number
vectors. Both limits are in the Hilbert norm. -/
def Graph (k : ℕ) (v w : State) : Prop :=
  ∃ a : ℕ → core, Tendsto (fun n => (a n : State)) atTop (𝓝 v) ∧
    Tendsto (fun n => (hamiltonian k (a n) : State)) atTop (𝓝 w)

/-- The unitary transports each core generator pair into its graph
closure. This states the domain and intertwining property of the
propagator explicitly, without assuming an energy or probability bound. -/
def Transports (k : ℕ) (U : Gate) : Prop :=
  ∀ v : core, Graph k (U v) (U (hamiltonian k v))

/-- The contribution from level i to the harmonic energy. -/
def occupation (v : State) (i : ℕ) := ((i:ℝ)+1/2)*‖v i‖^2

/-- All harmonic energy contributions are nonnegative. -/
theorem occupation_nn (v : State) (i : ℕ) : 0 ≤ occupation v i := by
  unfold occupation
  positivity

/-- Convergence in Hilbert norm implies convergence of every fixed
finite subsum of the harmonic expectation. -/
theorem occupation_limit {a : ℕ → State} {v : State} (ha : Tendsto a atTop (𝓝 v))
    (s : Finset ℕ) : Tendsto (fun n => ∑ i ∈ s, occupation (a n) i)
      atTop (𝓝 (∑ i ∈ s, occupation v i)) := by
  apply tendsto_finsetSum
  intro i _
  have h : Tendsto (fun n => a n i) atTop (𝓝 (v i)) :=
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).continuous.tendsto _).comp ha
  exact (h.norm.pow 2).const_mul _

/-- The form comparison passes to the closed graph by bounding all
finite subsums before forming the harmonic expectation. -/
theorem Graph.energy {k : ℕ} (hk : 0 < k) {v w : State} (h : Graph k v w) :
    Summable (occupation v) ∧ (∑' i, occupation v i) ≤ ‖v‖^2 + pairing v w := by
  obtain ⟨a,ha,hb⟩ := h
  have hh : Tendsto (fun n => pairing (a n) (hamiltonian k (a n))) atTop (𝓝 (pairing v w)) :=
    (Complex.continuous_re.tendsto _).comp (ha.inner (𝕜:=ℂ) hb)
  have he (s : Finset ℕ) : (∑ i ∈ s, occupation v i) ≤ ‖v‖^2 + pairing v w := by
    refine le_of_tendsto_of_tendsto (occupation_limit ha s) ((ha.norm.pow 2).add hh) ?_
    refine Eventually.of_forall fun n => ?_
    have hs : HasSum (occupation (a n)) (pairing (a n) (hamiltonian 1 (a n))) :=
      harmonic_sum (a n)
    exact (hs.summable.sum_le_tsum _ fun _ _ => occupation_nn _ _).trans
      (hs.tsum_eq.trans_le (energy_comparison hk (a n)))
  exact ⟨summable_of_sum_le (occupation_nn v) he,Real.tsum_le_of_sum_le (occupation_nn v) he⟩

/-- For a transported number state the harmonic expectation is
O((m+1)^k) uniformly over the propagator, including its time. -/
theorem Transports.moment {k : ℕ} (hk : 0 < k) {U : Gate} (h : Transports k U)
    (m : ℕ) :
    Summable (occupation (U (ket m))) ∧ (∑' i, occupation (U (ket m)) i) ≤
      1 + (4*((k:ℝ)+1))^k * ((m:ℝ)+1)^k := by
  obtain ⟨hs,hb⟩ := Graph.energy hk (h (ket m))
  rw [U.norm_map,ket_norm,one_pow,pairing,U.inner_map_map] at hb
  exact ⟨hs,hb.trans (add_le_add_right (ket_energy hk m) _)⟩

/-- Probability of observing a level at least N in number measurement. -/
def numberTail (v : State) (N : ℕ) := ∑' i : ℕ, if N ≤ i then ‖v i‖^2 else 0

/-- Markov's inequality applied to the actual number-basis law. -/
theorem markov {v : State} (h : Summable (occupation v)) (N : ℕ) :
    (N:ℝ) * numberTail v N ≤ ∑' i, occupation v i := by
  have hs : Summable fun i : ℕ => if N ≤ i then ‖v i‖^2 else 0 := by
    refine Summable.of_nonneg_of_le ?_ ?_ (sum_sq v).summable
    · intro i; split <;> positivity
    intro i
    split <;> simp
  rw [numberTail,← tsum_mul_left]
  refine (hs.mul_left _).tsum_le_tsum (fun i => ?_) h
  unfold occupation
  split
  next hi =>
    have hn : (N:ℝ) ≤ i := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [mul_zero]
  positivity

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
