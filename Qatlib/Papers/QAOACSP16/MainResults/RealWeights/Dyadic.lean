/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Variation
public import Qatlib.Papers.QAOACSP16.PredicateFour.Typicality.SourceTypicality
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite input for a grid position and an integer sampling rule

A code supplies a cell number and a dyadic point in the closed
cell. Its sampler compares the integer numerator with a random
integer assembled from b fair bits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The finite input alphabet for one weight. -/
structure Code (N b : ℕ) where
  /-- Index of the interval between adjacent grid points. -/
  left : Fin N
  /-- Numerator for the position in that interval. -/
  part : Fin (2^b+1)

/-- A binary integer assembled from b bits. -/
def binary (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

variable {N b : ℕ} {B : ℝ} (q : Code N b)

/-- Decoded position for analyzing the finite comparison. -/
def position := (q.left.val:ℝ) + q.part.val / (2:ℝ)^b

/-- Finite precision requirement on the supplied weight. -/
def accurate (w : Input B) := |index N w - position q| ≤ 1/(2:ℝ)^b

/-- The discrete position lies in the designated cell. -/
theorem in_cell : q.left.val ≤ position q ∧ position q ≤ q.left.val + 1 := by
  have h : (q.part.val:ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (show q.part.val ≤ 2^b by omega)
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add_right ((div_le_one (by positivity)).mpr h) _⟩

/-- Such a finite encoding exists for every weight and every
requested number of fractional bits. -/
theorem encodable (hB : 0 < B) (hN : 0 < N) (b : ℕ) (w : Input B) :
    ∃ c : Code N b, accurate c w := by
  obtain ⟨i,hl,hu⟩ := cell hN (index_mem hB N w)
  let x := (index N w-i.val) * (2:ℝ)^b
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hl) (by positivity)
  have ha : x ≤ (2:ℝ)^b :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h : ⌊x⌋₊ ≤ 2^b := by exact_mod_cast (Nat.floor_le hx).trans ha
  refine ⟨⟨i,⟨⌊x⌋₊,by omega⟩⟩,?_⟩
  rw [accurate,position]
  dsimp only
  have he : index N w - (i.val + (⌊x⌋₊:ℝ)/2^b) = (x - ⌊x⌋₊)/2^b := by
    unfold x
    field_simp
    ring
  rw [he,abs_div,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx)),
    abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
  exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) (by positivity)

/-- Only the b input bits and a bounded integer comparison enter
the random choice of the adjacent grid point. -/
def pick (bits : Fin b → Bool) : Fin (N+1) :=
  if (binary b bits).val < q.part.val then q.left.succ else q.left.castSucc

/-- The grid law for the supplied dyadic position. -/
def discrete (hN : 0 < N) : FinDist (Fin (N+1)) :=
  kernel hN (position q) ⟨(Nat.cast_nonneg _).trans (in_cell q).1,
    (in_cell q).2.trans (by exact_mod_cast q.left.isLt)⟩

/-- The actual binary sampler realizes the entire discrete law. -/
theorem pick_expect (hN : 0 < N) (f : Fin (N+1) → ℝ) :
    uniformCube.expect (fun bits => f (pick q bits)) = (discrete q hN).expect f := by
  let g (j : Fin (2^b)) := f (if j.val < q.part.val then q.left.succ else q.left.castSucc)
  have hg (j : Fin (2^b)) : g j = f q.left.castSucc +
      (if j.val < q.part.val then (1:ℝ) else 0) * (f q.left.succ - f q.left.castSucc) := by
    unfold g
    split <;> ring
  have he : (∑ bits, f (pick q bits)) = ∑ i, g i := (binary b).sum_comp g
  rw [uniformCube_expect,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,he,
    Finset.sum_congr rfl (fun i _ => hg i),Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,Finset.sum_boole,
    Fin.card_filter_val_lt,min_eq_right (show q.part.val ≤ 2^b by omega)]
  change _ = ∑ j, tent (position q) j * f j
  rw [interpolate q.left (in_cell q).1 (in_cell q).2,position]
  push_cast
  field_simp
  ring

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
