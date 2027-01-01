/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Range of the potential and the bound in Proposition 4

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


/-- Potential range in equation (40). -/
def width [Nonempty V] (W : V → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty W - Finset.univ.inf' Finset.univ_nonempty W

omit [DecidableEq V] in
/-- All potential differences are bounded by the range. -/
theorem inside_width [Nonempty V] (W : V → ℝ) (x y : V) : W x-W y ≤ width W :=
  sub_le_sub (Finset.le_sup' W (Finset.mem_univ x)) (Finset.inf'_le W (Finset.mem_univ y))

omit [DecidableEq V] in
/-- The range is nonnegative even for a constant potential. -/
theorem width_nonneg [Nonempty V] (W : V → ℝ) : 0 ≤ width W := by
  obtain ⟨x⟩ := ‹Nonempty V›
  simpa using inside_width W x x

omit [DecidableEq V] in
/-- Connected nontrivial graphs have maximum degree at least one. -/
theorem degree_one [Nontrivial V] (hc : G.Connected) : 1 ≤ (G.maxDegree:ℝ) := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne V
  have ht : 1 ≤ G.degree x := hc.preconnected.degree_pos_of_nontrivial x
  exact_mod_cast ht.trans (G.degree_le_maxDegree x)

/-- Weaken the direct path estimate to the normalization used in (39). -/
theorem coarser {N B d : ℝ} (hn : 1 < N) (hb : 0 ≤ B) (hd : 1 ≤ d) :
    1/(2*(B+d)*N^2) ≤ 1/(N-1)^2 := by
  apply one_div_le_one_div_of_le (pow_pos (by linarith) 2)
  have he := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(B+d) by linarith) (sq_nonneg N)
  nlinarith

/-- Proposition 4, for the actual normalized ground state and the algebraically ordered gap. -/
theorem proposition_four [Nontrivial V] (hc : G.Connected)
    (hs : IsSinglePeaked G (state G W)) :
    1/(2*(width W+G.maxDegree)*(Fintype.card V:ℝ)^2) ≤ separation G W := by
  have hn : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V))
  exact (coarser hn (width_nonneg W) (degree_one hc)).trans
    (peak_gap (state_eq G W) (state_pos hc W) hs)

/-- Proposition 5 without an additional eigenvector or strict-positivity hypothesis. -/
theorem proposition_five [Nonempty V] (hc : G.Connected) (hw : IsSingleBasin G W) :
    (G.induce {i : V | deltaSq G (state G W) i < 0}).Preconnected :=
  prop5 G (state_eq G W) (state_pos hc W) hw

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
