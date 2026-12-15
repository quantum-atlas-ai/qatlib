/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.BigOperators

/-!
# Common witnesses in uniform samples with replacement

A proposed pair has the finite set of its common neighbors as witnesses,
whether or not the pair is adjacent. Uniform sampling uses the measure on
all functions from the draw indices to the vertex type. Missing every
witness is equivalent to taking every draw in the complement, giving an
exact probability and a finite union criterion for a single successful seed.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Qatlib.Foundations.GraphSampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common-neighbor witness set for any two vertices. -/
def commonWitnesses (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- A witness is adjacent to both members of the proposed pair. -/
theorem mem_commonWitnesses {G : SimpleGraph V} [DecidableRel G.Adj] {u v x : V} :
    x ∈ commonWitnesses G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [commonWitnesses, SimpleGraph.mem_neighborFinset]

/-- The event that none of the draws lies in the witness set. -/
def missedWitnessSamples (witnesses : Finset V) (k : ℕ) : Set (Fin k → V) :=
  {draw | ∀ i, draw i ∉ witnesses}

/-- Missing a witness set is equivalent to each draw taking values in its complement. -/
def missedWitnessSamplesEquiv (witnesses : Finset V) (k : ℕ) :
    {f : Fin k → V // f ∈ missedWitnessSamples witnesses k} ≃
      (Fin k → ↥(witnessesᶜ : Finset V)) where
  toFun f i := ⟨f.val i, Finset.mem_compl.mpr (f.property i)⟩
  invFun f := ⟨fun i => (f i).val, fun i => Finset.mem_compl.mp (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The uniform law on ordered sequences of draws with replacement. -/
noncomputable def uniformVertexSamples (k : ℕ) : Measure (Fin k → V) :=
  Measure.uniformOfFinset Finset.univ

omit [DecidableEq V] in
/-- The uniform sample law is normalized when the vertex set is nonempty. -/
theorem uniformVertexSamples_univ [Nonempty V] (k : ℕ) :
    uniformVertexSamples (V := V) k Set.univ = 1 := by
  classical
  rw [uniformVertexSamples, Measure.uniformOfFinset_apply]
  simp
  exact ENNReal.div_self
    (pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)))
    (ENNReal.pow_ne_top (by simp))

/-- The exact probability of missing the witness set in every draw. -/
theorem uniformVertexSamples_miss (witnesses : Finset V) (k : ℕ) :
    uniformVertexSamples (V := V) k (missedWitnessSamples witnesses k) =
      (((Fintype.card V - witnesses.card) ^ k : ℕ) : ℝ≥0∞) /
        (((Fintype.card V) ^ k : ℕ) : ℝ≥0∞) := by
  classical
  let S := missedWitnessSamples witnesses k
  have hfilter : (Finset.univ.filter (fun f => f ∈ S)).card = Fintype.card S := by
    symm
    exact Fintype.card_of_finset' _ (by simp)
  have hcard := Fintype.card_congr (missedWitnessSamplesEquiv witnesses k)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl] at hcard
  change uniformVertexSamples k S = _
  rw [uniformVertexSamples, Measure.uniformOfFinset_apply, hfilter, hcard,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- If the sum of pairwise failure masses is less than one, a single draw
sequence hits the witness set of every designated pair. -/
theorem exists_uniform_samples_hitting_pairs [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pairs : Finset (V × V)) (k : ℕ)
    (hsmall : (∑ p ∈ pairs,
      (((Fintype.card V - (commonWitnesses G p.1 p.2).card) ^ k : ℕ) : ℝ≥0∞) /
        (((Fintype.card V) ^ k : ℕ) : ℝ≥0∞)) < 1) :
    ∃ draw : Fin k → V, ∀ p ∈ pairs, ∃ i, draw i ∈ commonWitnesses G p.1 p.2 := by
  classical
  by_contra! hn
  let bad := fun p : V × V => missedWitnessSamples (commonWitnesses G p.1 p.2) k
  have hall : (⋃ p ∈ pairs, bad p) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro draw
    obtain ⟨p, hp, hmiss⟩ := hn draw
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hmiss⟩⟩
  have hle := measure_biUnion_finset_le (μ := uniformVertexSamples (V := V) k) pairs bad
  rw [hall, uniformVertexSamples_univ] at hle
  simp only [bad, uniformVertexSamples_miss] at hle
  exact (not_lt_of_ge hle) hsmall

end Qatlib.Foundations.GraphSampling
