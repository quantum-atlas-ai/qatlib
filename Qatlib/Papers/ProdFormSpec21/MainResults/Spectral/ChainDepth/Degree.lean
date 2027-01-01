/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform interaction norm and incidence count on the path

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

/-- An injective endpoint map contributes at most once to the incidence of a site. -/
theorem one_endpoint (p : Fin n → Fin (n+1)) (hp : Function.Injective p)
    (j : Fin (n+1)) : (∑ i, if j = p i then 1 else 0 : ℕ) ≤ 1 := by
  by_cases h : ∃ a, j = p a
  · obtain ⟨a, rfl⟩ := h
    simp [hp.eq_iff]
  push Not at h
  simp [h]

/-- Every site touches at most two of the terms in the original ordered list. -/
theorem degree (j : Fin (n+1)) : incidence ends j (sweep n).flatten ≤ 2 := by
  let f := fun i : Fin n => if j ∈ ends i then 1 else (0:ℕ)
  have he (us : List (Fin n)) : incidence ends j us = (us.map f).sum := by
    induction us with
    | nil => rfl
    | cons i us ih => rw [incidence, ih, List.map_cons, List.sum_cons]
  rw [he, edge_sum]
  have hb (i : Fin n) : f i ≤ (if j = i.castSucc then 1 else 0) +
      (if j = i.succ then 1 else 0) := by
    by_cases hx : j = i.castSucc <;> by_cases hy : j = i.succ <;>
      simp [f, ends, hx, hy]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (one_endpoint _ (Fin.castSucc_injective n) j)
    (one_endpoint _ (Fin.succ_injective n) j)

/-- Uniform strength at each site, with no norm depending on chain length. -/
theorem site_bound (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1)) :
    strength (bond σ) ends j (sweep n).flatten ≤ 8 := by
  have h := incidence_strength (op := bond σ) (sites := ends) (us := (sweep n).flatten)
    (fun i _ => bond_norm σ i) j
  have hu : (incidence ends j (sweep n).flatten:ℝ) ≤ 2 := by exact_mod_cast degree j
  linarith only [h, hu]

/-- The same normalization used by the quantitative form of Lemma 3. -/
theorem chain_rms (σ : Fin D ≃ (Fin (n+1) → Bool)) :
    ∑ j, (strength (bond σ) ends j (sweep n).flatten)^2 ≤ (8:ℝ)^2*(↑(n+1)) :=
  strength_uniform (site_bound σ)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
