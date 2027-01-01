/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChordCounts
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uniform law on all labelled regular graphs

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
open scoped ENNReal

/-- The uniform measure on all labelled k-regular graphs. It is a
probability measure when this finite family is nonempty. -/
def draw (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) : Measure (SimpleGraph V) :=
  Measure.uniformOfFinset (family V k)

/-- A graph order is admissible for regular degree k if the sample
space on that many labels is nonempty. -/
def Legal (k n : ℕ) := (family (Fin n) k).Nonempty

/-- Normalization is stated with the nonempty family hypothesis. -/
theorem normalized (h : (family V k).Nonempty) : IsProbabilityMeasure (draw V k) := by
  let _ : MeasurableSingletonClass (SimpleGraph V) := ⟨fun _ => graph_measurable _⟩
  constructor
  rw [draw,Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr h).ne')
    (by simp)

/-- Probability of any event as an exact ratio of labelled counts. -/
theorem draw_count (k : ℕ) (P : SimpleGraph V → Prop) :
    (draw V k).real {G | P G} =
      (((family V k).filter P).card:ℝ)/(family V k).card := by
  let _ : MeasurableSingletonClass (SimpleGraph V) := ⟨fun _ => graph_measurable _⟩
  rw [measureReal_def,draw,Measure.uniformOfFinset_apply,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rfl

/-- The measure is carried by regular graphs, including at an
inadmissible size where the measure is zero. -/
theorem supported (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    ∀ᵐ G ∂draw V k, G.IsRegularOfDegree k := by
  let _ : MeasurableSingletonClass (SimpleGraph V) := ⟨fun _ => graph_measurable _⟩
  rw [ae_iff,draw,Measure.uniformOfFinset_apply]
  have he : (family V k).filter (fun G => ¬G.IsRegularOfDegree k) = ∅ := by
    ext G
    simp [in_family,uniform_iff]
  simp only [Set.mem_ofPred_eq,he,Finset.card_empty,Nat.cast_zero,ENNReal.zero_div]

/-- A uniform labelled count bound yields the probability bound
without requiring the family to be nonempty. -/
theorem probability_le {P : SimpleGraph V → Prop} (ha : 0 ≤ a)
    (h : (((family V k).filter P).card:ℝ) ≤ a*(family V k).card) :
    (draw V k).real {G | P G} ≤ a := by
  rw [draw_count]
  by_cases hn : (family V k).card = 0
  · simpa [hn] using ha
  exact (div_le_iff₀ (by positivity)).mpr h

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
