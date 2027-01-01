/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform cost of all commutator corrections at one site

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- The four pulses for an edge cost at most twice the combined site charges. -/
theorem block_weight (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (j : Fin N) (ps : List (τ × τ)) :
    strength (pulse op) (area sites) j (block ps).flatten ≤
      2 * (ps.map fun p => contribution op sites p.1 j + contribution op sites p.2 j).sum := by
  have hn : 0 ≤ (ps.map fun p => contribution op sites p.1 j).sum := by
    induction ps with
    | nil => exact le_rfl
    | cons z ps ih => exact add_nonneg (contribution_nonneg _ _ _ _) ih
  simp only [block, List.flatten_cons, List.flatten_nil, List.append_nil, strength_append,
    tap_weight, List.sum_map_add, abs_neg, abs_one, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

/-- Per-site charges are additive across all matchings. -/
theorem correction_weight (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (j : Fin N) (bs : List (List (τ × τ))) :
    strength (pulse op) (area sites) j (bs.flatMap block).flatten ≤
      2 * (bs.flatten.map fun p => contribution op sites p.1 j + contribution op sites p.2 j).sum := by
  induction bs with
  | nil => simp [strength]
  | cons ps bs ih =>
    rw [List.flatMap_cons, List.flatten_append, strength_append, List.flatten_cons,
      List.map_append, List.sum_append, mul_add]
    exact add_le_add (block_weight _ _ _ _) ih

/-- Site-strength multiplier for the entire schedule. -/
def overhead (k d : ℕ) : ℝ := 1 + 2*k*d

/-- Every site has a multiplicative bound, including sites where the input weight
vanishes. This estimate does not require a bound on each individual term. -/
theorem program_weight (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (hk : ∀ a ∈ gs.flatten, (sites a).card ≤ k) (hd : ∀ j, incidence sites j gs.flatten ≤ d)
    (ht : hs.flatten.Perm gs.flatten) (hp : bs.flatten.Perm (edges sites gs)) (j : Fin N) :
    strength (pulse op) (area sites) j (program hs bs).flatten ≤
      overhead k d * strength op sites j gs.flatten := by
  let f := fun a => contribution op sites a j
  have h := edges_bound (f := f) (fun a => contribution_nonneg _ _ _ _) hk hd
  have he := correction_weight op sites j bs
  rw [(hp.map _).sum_eq] at he
  rw [program, List.flatten_append, strength_append, mirror_weight, strength_perm op sites j ht]
  rw [strength_eq, overhead]
  dsimp only [f] at h
  linarith only [h, he]

/-- The root mean square hypothesis transfers with the same multiplier, uniformly in N. -/
theorem program_rms (hk : ∀ a ∈ gs.flatten, (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d)
    (ht : hs.flatten.Perm gs.flatten) (hp : bs.flatten.Perm (edges sites gs))
    (hj : ∑ j, (strength op sites j gs.flatten)^2 ≤ J^2*N) :
    ∑ j, (strength (pulse op) (area sites) j (program hs bs).flatten)^2 ≤
      (overhead k d * J)^2*N := by
  calc
    _ ≤ ∑ j, (overhead k d * strength op sites j gs.flatten)^2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (strength_nonneg _ _ _ _)
        (program_weight op hk hd ht hp j) _
    _ = (overhead k d)^2 * ∑ j, (strength op sites j gs.flatten)^2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
