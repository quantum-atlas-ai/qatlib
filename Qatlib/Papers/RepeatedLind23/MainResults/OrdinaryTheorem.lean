/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryRun

@[expose] public section

/-!
# Theorem 3 with ordinary PREPARE and SELECT access

The lifted polynomial word is compiled without control on the supplied
oracles. The request count includes both adjoint directions. Work includes
the routing and reference correction as well.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.Direct
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.LCU

variable {n : ℕ} {t ε : ℝ}

/-- A bound on ordinary queries, together with a bound on the same program
including fixed matrix gates. -/
def Charge (n : ℕ) (b : ∀ i, SequenceAt D L (K i)) (B : ℝ) :=
  (requests n b : ℝ) ≤ B ∧ (operations n b : ℝ) ≤ 2*B

/-- Charge transfer at arbitrary real bounds for the same direct word. -/
theorem charged {G : GKSL D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {p ω : Fin m → ℝ}
    {d : Fin m → ℕ} {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ} {B : ℝ}
    (h : Runs G a v p ω n t ε d w u) (hc : (work n w : ℝ) ≤ B) :
    ∃ b : ∀ i, SequenceAt D L (K i), Certified G a v p ω n t ε d b u ∧ Charge n b B := by
  obtain ⟨b,hb,hq,hg⟩ := from_run h
  refine ⟨b,hb,(Nat.cast_le.mpr hq).trans hc,?_⟩
  have hv : (operations n b : ℝ) ≤ 2 * (work n w : ℝ) := by exact_mod_cast hg
  exact hv.trans (mul_le_mul_of_nonneg_left hc (by norm_num))

/-- Ordinary access at every sufficient pass count, including all charges
and the two concrete layouts, uniformly over the Hamiltonian lists. -/
theorem at_count {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : 0 < t) (he : 0 < ε) (hL : 1 < Real.log (1/ε))
    (hs : passCount m t (Thermal.cost hm G (fun i => (v i).op) ω) ε ≤ n) :
    0 < n ∧ ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
      Certified G a v p ω n t ε (degrees a v ω n t ε) b u ∧
        Charge n b (533 * printed hm a v ω n t ε) := by
  obtain ⟨hn,w,u,hw,hc⟩ := above_threshold hm a ha v p ω h hp ht he hL hs
  obtain ⟨b,hb,hq⟩ := charged hw hc
  exact ⟨hn,b,u,hb,hq⟩

/-- From physical input lists to ordinary oracle instructions, without
amplification or postselection. The count includes PREPARE and SELECT and
their inverses. The additional work bound includes all fixed matrix gates,
with bath preparation accounted for independently. -/
theorem simulate (hm : 0 < m) (a : Terms D L) (ha : a.op.IsHermitian)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ G : GKSL D, G.ham = a.op ∧ Thermal.Matches G (fun i => (v i).op) p ∧
      ∀ t ε : ℝ, 0 < t → 0 < ε → 1 < Real.log (1/ε) →
        let C := Thermal.cost hm G (fun i => (v i).op) ω
        let n := passCount m t C ε
        0 < n ∧ (n : ℝ) < requested m t C ε + 1 ∧
          (n : ℝ) < (t + 2*t^2*C + m + 2) / ε ∧
          ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
            Certified G a v p ω n t ε (degrees a v ω n t ε) b u ∧
              (requests n b : ℝ) ≤ 533 * printed hm a v ω n t ε ∧
              (operations n b : ℝ) ≤ 1066 * printed hm a v ω n t ε := by
  obtain ⟨G,hG,h,hc⟩ := Direct.of_lists hm a ha v p ω hp
  refine ⟨G,hG,h,?_⟩
  intro t ε ht he hL C n
  obtain ⟨hn,hs,hb,w,u,hw,hq⟩ := hc t ε ht he hL
  obtain ⟨b,hb',hq',hg⟩ := charged hw hq
  exact ⟨hn,hs,hb,b,u,hb',hq',hg.trans (le_of_eq (by ring))⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
