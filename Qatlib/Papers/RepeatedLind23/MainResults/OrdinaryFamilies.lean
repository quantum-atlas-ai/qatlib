/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryTheorem

@[expose] public section

/-!
# Local precision and the original pass count with ordinary queries

Separate bounds cover counts meeting the collision threshold, the
original schedule and fixed-pass input families.
The explicit coefficient of the logarithm includes the bath count.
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
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

variable {n : ℕ} {t ε : ℝ}

/-- At any count meeting the collision threshold the local logarithm
and the physical time dependence give an explicit all-parameter bound. -/
theorem with_local_cost {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : count hm G (fun i => (v i).op) ω t ε ≤ n) :
    0 < n ∧ ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
      Certified G a v p ω n t ε (degrees a v ω n t ε) b u ∧
        Charge n b (n * ∑ i, tariff m n t ε
          (physicalStepAlphaNorm (coefficientMass a.coeff) (interactionMass (v i)) |ω i| m n t)) := by
  obtain ⟨hn,w,u,hw⟩ := Direct.schedule hm a ha v p ω h hp ht he he' hs
  obtain ⟨b,hb,hq⟩ := charged hw (total_cost hm hn ht he he' hw)
  exact ⟨hn,b,u,hb,hq⟩

/-- The original collision count suffices for fixed physical data at
sufficiently small positive error. Both bounds apply to the same words. -/
theorem original {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r →
      let n := count hm G (fun i => (v i).op) ω t ε
      0 < n ∧ ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
        Certified G a v p ω n t ε (degrees a v ω n t ε) b u ∧
          Charge n b (min (4005 * m * n * qsvtLogFactor ε) (4005 * printed hm a v ω n t ε)) := by
  obtain ⟨r,hr,hc⟩ := original_count hm a ha v p ω h hp ht
  refine ⟨r,hr,?_⟩
  intro ε he hs n
  obtain ⟨hn,w,u,hw,hq,hp'⟩ := hc ε he hs
  obtain ⟨b,hb,hb'⟩ := charged hw (le_min hq hp')
  exact ⟨hn,b,u,hb,hb'⟩

/-- At fixed counts and a common bound on normalized durations the ordinary
query estimate is uniform in the lists and time whenever the chosen ideal
collision map reaches its allocated error. -/
theorem fixed_count (hm : 0 < m) (hn : 0 < n) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {D L : ℕ} {K : Fin m → ℕ} {G : GKSL D} (a : Terms D L), a.op = G.ham →
        ∀ (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
        ∀ t ε : ℝ, 0 < t → 0 < ε → ε ≤ r → Bounded a v ω n t B →
          correspondenceError G (Thermal.baths G.ham (fun i => (v i).op) ω t n)
            (fun i => Thermal.state (p i)) t n ≤ ε/2 →
          ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
            Certified G a v p ω n t ε (degrees a v ω n t ε) b u ∧
            Charge n b (4005 * m * n * qsvtLogFactor ε) := by
  obtain ⟨r,hr,h⟩ := fixed_passes hm hn B
  refine ⟨r,hr,?_⟩
  intro D L K G a ha v p ω hp t ε ht he hs hb hc
  obtain ⟨w,u,hw,hq⟩ := h a ha v p ω hp t ε ht he hs hb hc
  obtain ⟨b,hb',hg⟩ := charged hw hq
  exact ⟨b,u,hb',hg⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
