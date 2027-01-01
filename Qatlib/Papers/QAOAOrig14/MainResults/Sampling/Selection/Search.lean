/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Joint
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Executable
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Hoeffding
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.BitBudget

@[expose] public section

/-!
# An angle and a string from the same finite search

The quantum input is the table of independently repeated measurements
at the prescribed grid settings. The classical decision rule never uses
the unknown exact expectations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {V I : Type} [Fintype I] {p N r : ℕ}
variable (C : Clauses V I)

variable [DecidableEq V] [Fintype V]

/-- Explicit joint guarantee at inverse error k and inverse failure rate s.
The exact total and a fixed-depth polynomial envelope are given for
the same table that supplies the output. -/
theorem search (p : ℕ) {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    let m := Fintype.card I
    let n := Fintype.card V
    let N := subdivisions m n p k
    let r := samples m p N k s
    Fintype.card (Row p N × Fin r) = calls m n p k s ∧
      calls m n p k s ≤ (2+24*m*p*(n+2*m)*k)^(4*p) * (1+15*k^2*m^2*s) ∧
      1 - 1/(s:ℝ) ≤ chance (sweep C p N r)
        (Meets C (samples_pos m p N k s) (maximum C p - 1/k) (maximum C p - 2/(3*k))) := by
  intro m n N r
  refine ⟨calls_eq _ _ _ _ _,calls_bound _ _ _ _ hs,?_⟩
  have hδ : 0 < 1/(3*k : ℝ) := by positivity
  have h := confidence C p hδ hδ (by exact_mod_cast hs : (0:ℝ)<s)
    (subdivisions_pos m n p k) (samples_pos m p N k s)
    (mesh m n p k) (bit_budget m p N hk hs)
  have he : 1/(3*k:ℝ)+2*(1/(3*k:ℝ)) = 1/k := by ring
  have hd : 1/(3*k:ℝ)+1/(3*k:ℝ) = 2/(3*k:ℝ) := by ring
  rw [he,hd] at h
  exact h

private theorem chance_mono {X : Type} [Fintype X] (d : FinDist X)
    {E F : X → Prop} (h : ∀ x, E x → F x) : chance d E ≤ chance d F := by
  classical
  rw [chance_eq,chance_eq]
  unfold expect
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (d.nonneg x)
  by_cases hx : E x
  · simp [hx,h x hx]
  · by_cases hf : F x <;> simp [hx,hf]

variable {l : ℕ}

/-- The record of an actual array selection, expressed as a single test
of the returned row, repetition, measured string and true mean. -/
def Returned (A : Clauses V (Fin l)) (hr : 0 < r) (τ η : ℝ) (ω : Data V p N r) : Prop :=
  let result := selectTable (row_pos p N) hr A ω
  let θ := setting result.1
  θ ∈ box p ∧
    |A.mean θ.1 θ.2 - maximum A p| ≤ τ ∧
    ω result.1 result.2.1 = result.2.2 ∧
    maximum A p - η ≤ A.cost result.2.2 ∧
    A.cost result.2.2 ≤ A.cost (output A hr ω)

/-- The executable algorithm returns angles with true mean within tolerance
and a string actually measured at those angles, with one joint probability. -/
theorem array_search (A : Clauses V (Fin l)) (p : ℕ) {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    let n := Fintype.card V
    let N := subdivisions l n p k
    let r := samples l p N k s
    1 - 1/(s:ℝ) ≤ chance (sweep A p N r)
      (Returned A (samples_pos l p N k s) (1/k) (2/(3*k))) := by
  intro n N r
  have h := (search A p hk hs).2.2
  rw [Fintype.card_fin] at h
  refine h.trans (chance_mono _ ?_)
  intro ω hω
  unfold Returned
  rw [selectTable_eq]
  exact ⟨hω.1,mean_error A _ hω,rfl,hω.2.2⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
