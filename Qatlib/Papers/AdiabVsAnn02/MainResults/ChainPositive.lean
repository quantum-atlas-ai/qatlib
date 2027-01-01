/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundSigns
public import Qatlib.Papers.AdiabVsAnn02.MainResults.PathMinima
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricSuccess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Strict positivity on finite Hamming chains

Before the final endpoint a positive field connects all adjacent
weights. At the endpoint the minimal cost occurs only at zero.
The resulting positivity is pointwise in n and gives no uniform
lower bound as n increases.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix
variable {n q : ℕ} {d s : ℝ}

/-- All entries outside the driver diagonal are nonpositive. -/
theorem driver_off (n : ℕ) : OffNonpos (unitDriver n) := by
  intro i j hij
  rw [unitDriver,Matrix.sub_apply,Matrix.smul_apply,one_apply_ne hij,smul_zero,
    sub_nonpos,spinSx]
  split
  · positivity
  · split <;> positivity

/-- A single positive-strength field connects adjacent Hamming layers. -/
theorem driver_step (i : Fin n) : unitDriver n i.castSucc i.succ < 0 := by
  have hh : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  have hp : 0 < (n:ℝ)-i.val := sub_pos.mpr (by exact_mod_cast i.isLt)
  rw [unitDriver,Matrix.sub_apply,Matrix.smul_apply,one_apply_ne hh,smul_zero,
    sub_lt_zero,spinSx]
  simp only [Fin.val_castSucc,Fin.val_succ,ite_true]
  positivity

/-- Positive ordered gap for a chain with every neighboring edge
strictly negative and a nonpositive off-diagonal. -/
theorem chain_positive {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (ha : A.IsHermitian)
    (hn : 0 < n) (h : OffNonpos A) (he : ∀ i : Fin n, A i.castSucc i.succ < 0) :
    0 < lowTwoGapD A ha := by
  apply gap_of_index ha (by rw [Fintype.card_fin]; omega) 0
  intro u hu x hx hz
  funext i
  change x i = 0
  induction i using Fin.induction with
  | zero => exact hz
  | succ j ih => exact propagate ha h hu hx ih (he j)

private theorem chain_path {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (ha : A.IsHermitian)
    (hn : 0 < n) (hd : 0 < d) (f : Fin (n+1) → ℝ)
    (hf : ∀ i, i ≠ 0 → f 0 < f i) (hs : s ≤ 1)
    (he : A = (1-s) • (d • unitDriver n) + s • diagonal f) : 0 < lowTwoGapD A ha := by
  rcases hs.eq_or_lt with h|h
  · subst s
    exact diagonal_positive ha (by rw [Fintype.card_fin]; omega) f (by simpa using he) 0 hf
  have hp : 0 < 1-s := sub_pos.mpr h
  have ho (i j) (hij : i ≠ j) : A i j = (1-s)*(d*unitDriver n i j) := by
    rw [he,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,
      diagonal_apply_ne _ hij]
    simp
  apply chain_positive ha hn
  · intro i j hij
    rw [ho i j hij]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le
      (mul_nonpos_of_nonneg_of_nonpos hd.le (driver_off n i j hij))
  · intro i
    have hij : i.castSucc ≠ i.succ := by intro h'; have := congrArg Fin.val h'; simp at this
    rw [ho _ _ hij]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hd (driver_step i))

/-- The symmetric finite chain has strictly positive gap at every
point of the path for q ≥ 3 and n ≥ 3. -/
theorem symmetric_positive_at (hq : 3 ≤ q) (hn : 3 ≤ n) (hs : s ≤ 1) :
    0 < symGapAt q n s := by
  refine chain_path (symH_isHermitian q n s) (by omega)
    (d := (Nat.choose (n-1) 2:ℝ)) (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1))
    (fun i => cost13 q n i.val) ?_ hs rfl
  intro i h
  rw [Fin.val_zero,cost13_zero]
  have hp : i.val ≠ 0 := fun e => h (Fin.ext e)
  exact Annealing.cost_positive hn hq (by omega) (by omega)

/-- In the finite cubic example the minimum is positive despite its
exponentially small upper bound for large n. -/
theorem symmetric_positive (hq : 3 ≤ q) (hn : 3 ≤ n) : 0 < symGap q n := by
  obtain ⟨s,hs,he⟩ := symmetric_attains q n
  exact (symmetric_positive_at hq hn hs.2).trans_eq he

/-- Strict positivity for the spike at every fixed positive field.
The spike layer must be distinct from weight zero. -/
theorem spike_positive_at (hn : 4 ≤ n) (hd : 0 < d) (hs : s ≤ 1) :
    0 < spikeFieldGap n d s := by
  refine chain_path (spikeField_isHermitian n d s) (by omega) hd
    (fun i => spikeCost n i.val) ?_ hs rfl
  intro i h
  have hp : i.val ≠ 0 := fun e => h (Fin.ext e)
  rw [Fin.val_zero,spikeCost,ite_eq_right (by omega : 0 ≠ n/4),Nat.cast_zero,spikeCost]
  split
  · exact_mod_cast (show 0 < n by omega)
  · exact_mod_cast (show 0 < i.val by omega)

/-- The minimum at any fixed positive field is positive for n ≥ 4. -/
theorem spike_positive (hn : 4 ≤ n) (hd : 0 < d) :
    0 < sInf (spikeFieldGap n d '' Set.Icc (0:ℝ) 1) := by
  obtain ⟨s,hs,he⟩ := spike_attains n d
  exact (spike_positive_at hn hd hs.2).trans_eq he

/-- Positivity for the original spike entry point. -/
theorem original_spike_positive (hn : 4 ≤ n) : 0 < spikeGap n :=
  spike_positive hn (d := ((n:ℝ)-1)/2)
    (by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn])

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
