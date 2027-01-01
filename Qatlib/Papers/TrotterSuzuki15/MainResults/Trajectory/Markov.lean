/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.EnergyGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The even-potential number-state tail under the stated Hamiltonian evolution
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


/-- Physical generator convention for the closed even-polynomial
Hamiltonian. The graph of H is exactly the derivative graph of the
unitary group, with the time-evolution scalar −i removed. -/
def GeneratedBy (k : ℕ) (U : ℝ → Gate) : Prop :=
  (∀ s t v, U (s+t) v = U s (U t v)) ∧
    ∀ v w : State, Graph k v w ↔
      HasDerivAt (fun t => U t v) ((-Complex.I) • w) 0

/-- The generator identity implies transport of its closed graph.
The proof uses the time-addition law and differentiation at zero. -/
theorem GeneratedBy.transports {k : ℕ} {U : ℝ → Gate}
    (h : GeneratedBy k U) (s : ℝ) : Transports k (U s) := by
  intro v
  have hv : Graph k v (hamiltonian k v) := ⟨fun _ => v,tendsto_const_nhds,tendsto_const_nhds⟩
  have hd := (h.2 _ _).mp hv
  let A := (U s : State →L[ℂ] State).restrictScalars ℝ
  have he : (fun t => U t (U s v)) = A ∘ (fun t => U t v) := by
    funext t
    change U t (U s v) = U s (U t v)
    rw [← h.1,← h.1,add_comm]
  apply (h.2 _ _).mpr
  rw [he,← map_smul]
  exact A.hasFDerivAt.comp_hasDerivAt _ hd

/-- Explicit constant in the uniform number-state bound for
q = 2k. The dependence on k is independent of the occupation and time. -/
def momentConstant (k : ℕ) := 1 + (4*((k:ℝ)+1))^k

/-- The final application on page 5 for an even potential. The
harmonic energy and number tail are bounded uniformly over all
times by Cₖ (m+1)^k. The shift by one covers the vacuum. -/
theorem GeneratedBy.energy_tail {k : ℕ} (hk : 0 < k) {U : ℝ → Gate}
    (h : GeneratedBy k U) (s : ℝ) (m : ℕ) :
    let v := U s (ket m)
    Summable (occupation v) ∧
    (∑' i, occupation v i) ≤ momentConstant k * ((m:ℝ)+1)^k ∧
    ∀ N : ℕ, (N:ℝ) * numberTail v N ≤ momentConstant k * ((m:ℝ)+1)^k := by
  obtain ⟨hs,he⟩ := Transports.moment hk (h.transports s) m
  have h1 : 1 ≤ ((m:ℝ)+1)^k := one_le_pow₀ (by simp)
  have hb := he.trans (show 1 + (4*((k:ℝ)+1))^k * ((m:ℝ)+1)^k ≤
      momentConstant k * ((m:ℝ)+1)^k by unfold momentConstant; linarith)
  exact ⟨hs,hb,fun N => (markov hs N).trans hb⟩

/-- Given any positive probability tolerance, one explicit cutoff
on the (m+1)^(q/2) scale works simultaneously for all real durations.
Only the probability tail is controlled here. -/
theorem GeneratedBy.uniform_tail {k : ℕ} (hk : 0 < k) {U : ℝ → Gate}
    (h : GeneratedBy k U) {δ : ℝ} (hδ : 0 < δ) (m N : ℕ)
    (hN : momentConstant k / δ * ((m:ℝ)+1)^k ≤ N) (s : ℝ) :
    numberTail (U s (ket m)) N ≤ δ := by
  have hc : 0 < momentConstant k := by unfold momentConstant; positivity
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hN
  apply (mul_le_mul_iff_right₀ hn).mp
  have he := (h.energy_tail hk s m).2.2 N
  refine he.trans ?_
  rw [div_mul_eq_mul_div] at hN
  exact (div_le_iff₀ hδ).mp hN

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
