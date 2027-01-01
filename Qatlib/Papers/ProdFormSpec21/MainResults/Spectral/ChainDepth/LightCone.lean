/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Excitation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact light cone of a disjoint parallel pass

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- An untouched site cannot acquire amplitude from one-excitation coordinates elsewhere. -/
theorem untouched (t : ℝ) (h : v (point σ j) = 0) (hd : ∀ i ∈ us, j ∉ ends i) :
    (productStep t (us.map (bond σ)) *ᵥ v) (point σ j) = 0 := by
  induction us with
  | nil => simpa [productStep] using h
  | cons i us ih =>
    have hh := ih (fun k hk => hd k (List.mem_cons_of_mem _ hk))
    have he : exchange i j = j := outside (hd i List.mem_cons_self)
    change ((HamiltonianEvolution (bond σ i) t * productStep t (us.map (bond σ))) *ᵥ v) _ = _
    rw [← mulVec_mulVec]
    exact zero_at σ i t hh (by rwa [he])

/-- All disjoint pulses in a layer together advance the front by at most one site. -/
theorem disjoint_front (t : ℝ) (h : Front σ r v)
    (hd : us.Pairwise (fun i k => Disjoint (ends i) (ends k))) :
    Front σ (r+1) (productStep t (us.map (bond σ)) *ᵥ v) := by
  induction us with
  | nil =>
    intro j hj
    simpa [productStep] using h j (by omega)
  | cons i us ih =>
    intro j hj
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hd
    have he := ih hb j hj
    change ((HamiltonianEvolution (bond σ i) t * productStep t (us.map (bond σ))) *ᵥ v) _ = _
    rw [← mulVec_mulVec]
    apply zero_at σ i t he
    by_cases ht : j ∈ ends i
    · have hw := speed i (exchange i j)
      rw [exchange_twice] at hw
      have hx : exchange i j ∈ ends i := by
        simp only [ends, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl <;> simp [exchange]
      exact untouched t (h _ (by omega)) (fun k hk => Finset.disjoint_left.mp (ha k hk) hx)
    rwa [outside ht]

/-- A list of physical disjoint rounds has a front bounded by its depth,
independently of how often each term is used. -/
theorem layer_front (t : ℝ) (hd : DisjointGroups ends w gs)
    (σ : Fin D ≃ (Fin (n+1) → Bool)) :
    Front σ gs.length
      (productStep t (labelledLayers (bond σ) gs) *ᵥ basis (point σ 0)) := by
  induction gs with
  | nil => simpa [labelledLayers, grouped, productStep] using initial_front σ
  | cons us gs ih =>
    have hx := (hd us List.mem_cons_self).2
    have ht := ih (fun l h => hd l (List.mem_cons_of_mem _ h))
    rw [labelled_cons, List.length_cons]
    change Front σ _ ((HamiltonianEvolution (us.map (bond σ)).sum t *
      productStep t (labelledLayers (bond σ) gs)) *ᵥ _)
    rw [← mulVec_mulVec, disjoint_exponential (supported σ us) hx]
    exact disjoint_front t ht hx

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
