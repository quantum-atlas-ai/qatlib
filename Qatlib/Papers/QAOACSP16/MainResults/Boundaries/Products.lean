/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Population
public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Spectral

@[expose] public section

/-!
# Distinct Pauli words and the measured product states of Corollary 7

The two-bit encoding is injective on Pauli words, even for different
words with identical physical sites. This is where the improved error
bound becomes available without another hypothesis on the source.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open RealWeights RealWeights.Grid Pauli MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] {m k d : ℕ} {a B : ℝ} (H : Hamiltonian V m)
variable (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]

/-- Distinct encoded supports follow from distinct Pauli words. -/
theorem distinct : Function.Injective H.terms.support :=
  Pauli.injective.comp H.distinct

variable [DecidableEq V]

/-- On typical true inputs every accurate finite encoding permits the
existing measured circuit to find a low-energy product state. -/
theorem product_state (ha : 0 < a) (hB : 0 < B)
    (ha' : ∀ i, ∀ᵐ w ∂M i, a ≤ |w.val|) (hc : ∀ i, ∫ w, w.val ∂M i = 0)
    (hw : ∀ i, (sites (H.symbol i)).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ sites (H.symbol i)).card ≤ d)
    (hm : 0 < m) (hd' : 0 < d) :
    let v := Pauli.floor k a
    let N := Budget.cells (2*k) d B v
    let b := bits m N
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧
      1 - risk (2*k) m B v ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N b, (∀ i, accurate (q i) (w i)) →
        3/4 ≤ H.success k d a B w q := by
  intro v N b
  obtain ⟨G,hG,hμ,hq⟩ := guaranteed H.terms H.pattern (H.encodes hw) hB M hc (distinct H)
    (H.arity hw) (H.degree hd) hm hd' (floor_pos k ha) (H.moment M ha ha' hw)
  refine ⟨G,hG,hμ,fun w hw q he => (hq w hw q he).trans ?_⟩
  refine Greedy.Avg.mono _ fun s => Generalized.record_mono _ _ _ ?_
  intro y hy
  rw [H.energy_eq]
  exact neg_le_neg hy

/-- The spectral minimum of the actual matrix inherits the same
input probability bound, independent of the incidence degree. -/
theorem minimum (ha : 0 < a) (hB : 0 < B) (ha' : ∀ i, ∀ᵐ w ∂M i, a ≤ |w.val|)
    (hc : ∀ i, ∫ w, w.val ∂M i = 0) (hw : ∀ i, (sites (H.symbol i)).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ sites (H.symbol i)).card ≤ d)
    (hm : 0 < m) (hd' : 0 < d) :
    let v := Pauli.floor k a
    let E := {w : Fin m → Input B | ground (H.operator (fun i => (w i).val)) ≤
      -Budget.margin (2*k) d m B v}
    MeasurableSet E ∧ 1 - risk (2*k) m B v ≤ (Measure.pi M).real E := by
  intro v E
  refine ⟨measurableSet_le (H.continuous B).measurable measurable_const,?_⟩
  obtain ⟨G,_,hμ,hg⟩ := product_state H M ha hB ha' hc hw hd hm hd'
  refine hμ.trans (measureReal_mono ?_)
  intro w hw
  let N := Budget.cells (2*k) d B v
  choose q hq using fun i => encodable hB (Budget.cells_pos (2*k) d B v) (bits m N) (w i)
  exact H.of_success w q (hg w hw q hq)

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
