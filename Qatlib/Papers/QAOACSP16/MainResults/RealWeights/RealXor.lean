/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Procedure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Generalized XOR with arbitrary bounded independent coefficient laws

Only the average variance is bounded below. The output is a
measurement selected using finite integer arithmetic. The true
real weights enter only in the definition of the target event.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Xor

open MeasureTheory Grid Quadratic
open PredicateFour.Typicality

variable {V : Type} {m k D : ℕ} {B v : ℝ} (H : Fin m → Finset V)
variable (hn : ∀ i, (H i).Nonempty)

/-- The unattenuated monomials of Lemma 4. -/
def terms : Terms V m where
  support := H
  active := hn
  scale _ := 1
  bounded _ := by simp

/-- Scalar coefficients use only the first integer component. -/
def pattern (m : ℕ) : Pattern m where
  orientation _ := true
  degree _ := 0

/-- The integer representation has no irrational component here. -/
theorem exact_pattern : describes (pattern m) 0 (terms H hn) := by
  intro i
  simp [terms,pattern]

variable [Fintype V] [DecidableEq V]

/-- Success against the original average real score, including
an arbitrary additive baseline. -/
theorem typical (hB : 0 < B) (M : Fin m → Measure (Input B))
    [∀ i, IsProbabilityMeasure (M i)]
    (hc : ∀ i, ∫ x, x.val ∂M i = 0) (hw : ∀ i, (H i).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ H i).card ≤ D)
    (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hv : 0 < v)
    (hvar : v*m ≤ ∑ i, ∫ x, x.val ^ 2 ∂M i) (μ : ℝ) :
    let A := terms H hn
    let N := Budget.cells k D B v
    let b := bits m N
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧
      1 - Budget.loss k D m B v ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N b, (∀ i, accurate (q i) (w i)) →
        3/4 ≤ (coins m b).expect (fun s =>
          let z := draw q s
          (A.circuit k D B v z).probEvent fun y =>
            let out := A.result (pattern m) 0 (Budget.shots_pos k D B v) z y
            μ + B * Budget.strength k B v / Real.sqrt D ≤
              μ + (∑ i, (w i).val * charFun (H i) out) / m) := by
  intro A N b
  have hmass : v*m ≤ A.mass M := by
    simpa only [Terms.mass,A,terms,one_pow,one_mul] using hvar
  obtain ⟨G,hG,hμ,hg⟩ := A.guaranteed _ (exact_pattern H hn) hB M hc hw hd hm hk hD hv hmass
  refine ⟨G,hG,hμ,fun w hw q hq => (hg w hw q hq).trans ?_⟩
  refine Greedy.Avg.mono _ fun s => Generalized.record_mono _ _ _ ?_
  intro y hy
  rw [add_le_add_iff_left,le_div_iff₀ (by positivity : 0 < (m:ℝ))]
  rw [show B * Budget.strength k B v / Real.sqrt D * m = Budget.margin k D m B v by
    rw [Budget.margin];ring]
  simpa only [A,Terms.value,terms,one_mul] using hy

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Xor
