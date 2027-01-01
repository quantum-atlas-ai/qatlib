/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.LightCone
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A linear lower bound for implementing a prescribed physical step exactly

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

/-- A sweep from the left endpoint to the right endpoint, written in matrix order. -/
def sweep (n : ℕ) := (prefixEdges n n le_rfl).map (fun i => [i])

/-- Each edge occurs precisely once. -/
theorem sweep_edges (n : ℕ) : (sweep n).flatten = (List.finRange n).reverse := by
  have he (us : List (Fin n)) : (us.map (fun i => [i])).flatten = us := by
    induction us with
    | nil => rfl
    | cons i us ih => simp [ih]
  rw [sweep, he, prefixEdges]
  change ((List.finRange n).map id).reverse = _
  rw [List.map_id]

/-- A list of single-edge layers has exactly the intended generators. -/
theorem sweep_terms (σ : Fin D ≃ (Fin (n+1) → Bool)) :
    labelledLayers (bond σ) (sweep n) =
      (prefixEdges n n le_rfl).map (bond σ) := by
  unfold sweep
  generalize prefixEdges n n le_rfl = us
  induction us with
  | nil => rfl
  | cons i us ih =>
    rw [List.map_cons, labelled_cons, ih]
    simp

/-- The end-to-end matrix element has exact modulus sin(t)^n. -/
theorem signal (σ : Fin D ≃ (Fin (n+1) → Bool)) (ht : 0 < t) (hu : t < Real.pi) :
    ‖(productStep t (labelledLayers (bond σ) (sweep n)) *ᵥ basis (point σ 0))
      (point σ (Fin.last n))‖ = Real.sin t ^ n := by
  rw [sweep_terms]
  exact (prefix_amplitude σ (le_refl n) ht hu).2

/-- Every exact reproduction by disjoint layers of the same edge pulses
needs at least n rounds. The runtime is fixed and the conclusion allows
arbitrary repetition, omission or reordering of the terms. -/
theorem exact_lower (ht : 0 < t) (hu : t < Real.pi) (hd : DisjointGroups ends w gs)
    (he : productStep t (labelledLayers (bond σ) gs) =
      productStep t (labelledLayers (bond σ) (sweep n))) :
    n ≤ gs.length := by
  by_contra! h
  have hz := layer_front t hd σ (Fin.last n) h
  have hp := signal σ ht hu
  rw [← he, hz, norm_zero] at hp
  exact (pow_pos (Real.sin_pos_of_pos_of_lt_pi ht hu) n).ne hp

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
