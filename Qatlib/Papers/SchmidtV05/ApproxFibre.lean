/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Fourier.RelaxedPeriods.PhaseWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loosely periodic fibres and the small-frequency window

[SchmidtVollmer2005] requires both a nearby copy of every period and a
local-injectivity converse at a good seed. In the Fourier readout,
pairing a period with a dual point contributes an integer turn. The
remaining phase comes from the coordinate rounding and the displaced
grid point. Centring the former at the middle of the period box
and restricting the frequency bounds their combined spread.
-/

@[expose] public section

namespace Qatlib.Papers.SchmidtV05.ApproxFibre

open Qatlib.Concepts.RelaxedPeriods.PhaseWindow
open scoped BigOperators Classical

/-- Definition 1 at one good seed. Every period has a disturbed copy,
and collisions also lie within a disturbed period of that seed. -/
def GoodSeed {r : ℕ} {S : Type*} (f : (Fin r → ℤ) → S)
    (L : AddSubgroup (Fin r → ℝ)) (v : Fin r → ℤ) : Prop :=
  (∀ p ∈ L, ∃ w : Fin r → ℝ, (∀ i, |w i| < 2) ∧
    ∃ u : Fin r → ℤ, (∀ i, (u i : ℝ) = (v i : ℝ) + p i + w i) ∧ f v = f u) ∧
  (∀ u : Fin r → ℤ, f v = f u → ∃ p ∈ L, ∃ w : Fin r → ℝ,
    (∀ i, |w i| < 2) ∧ ∀ i, (v i : ℝ) - u i = p i + w i)

/-- The finite-box density premise of the loose-periodicity model. -/
def GoodSeedDensity {r : ℕ} {S : Type*} (f : (Fin r → ℤ) → S)
    (L : AddSubgroup (Fin r → ℝ)) (box : Finset (Fin r → ℤ)) (density : ℝ) : Prop :=
  box.Nonempty ∧ 0 < density ∧
    density ≤ ((box.filter (GoodSeed f L)).card : ℝ) / box.card

/-- The Euclidean pairing used in the Fourier phase. -/
def pairing {r : ℕ} (x y : Fin r → ℝ) : ℝ := ∑ i, x i * y i

/-- Bounding each coordinate bounds the absolute dot product. -/
theorem pairing_abs_le {r : ℕ} (x y : Fin r → ℝ) (X Y : ℝ)
    (hX : 0 ≤ X) (hx : ∀ i, |x i| ≤ X) (hy : ∀ i, |y i| ≤ Y) :
    |pairing x y| ≤ (r : ℝ) * (X * Y) := by
  unfold pairing
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin r, X * Y := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hX
    _ = _ := by simp

/-- A period in the coordinate box has rounding phase within one eighth
of a turn of the common midpoint phase. -/
theorem rounding_phase_bound {r : ℕ} (hr : 0 < r) (q : ℝ) (hq : 0 < q)
    (p d : Fin r → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ q)
    (hd : ∀ i, |d i| ≤ 1 / (4 * (r : ℝ) * q)) :
    |pairing p d - pairing (fun _ => q / 2) d| ≤ 1 / 8 := by
  have hmid (i : Fin r) : |p i - q / 2| ≤ q / 2 := by
    obtain ⟨hlo, hhi⟩ := hp i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : pairing p d - pairing (fun _ => q / 2) d =
      pairing (fun i => p i - q / 2) d := by
    simp only [pairing, sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  have h := pairing_abs_le (fun i => p i - q / 2) d
    (q / 2) (1 / (4 * (r : ℝ) * q)) (by positivity) hmid hd
  convert h using 1
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  norm_num

/-- Under the small-frequency cutoff, the position disturbance contributes
at most one thirty-second of a turn. -/
theorem disturbance_phase_bound {r : ℕ} (hr : 0 < r) (q : ℝ) (hq : 0 < q)
    (w : Fin r → ℝ) (z : Fin r → ℤ) (hw : ∀ i, |w i| ≤ 2)
    (hz : ∀ i, |(z i : ℝ)| ≤ q / 32) :
    |pairing w (fun i => (z i : ℝ) / (2 * (r : ℝ) * q))| ≤ 1 / 32 := by
  have hscale : 0 < 2 * (r : ℝ) * q := by positivity
  have hdiv (i : Fin r) :
      |(z i : ℝ) / (2 * (r : ℝ) * q)| ≤ (q / 32) / (2 * (r : ℝ) * q) := by
    rw [abs_div, abs_of_pos hscale]
    exact div_le_div_of_nonneg_right (hz i) hscale.le
  have h := pairing_abs_le w _ 2 ((q / 32) / (2 * (r : ℝ) * q)) (by norm_num) hw hdiv
  convert h using 1
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- At a retained rounded dual frequency, the disturbed fibre has
the bounds obtained by a half-magnitude projection and the triangle
inequality. The exact fibre and the dual-pairing promise are inputs. -/
theorem small_frequency_mass {α : Type*} {r : ℕ} (hr : 0 < r) (q : ℝ) (hq : 0 < q)
    (s : Finset α) (hs : s.Nonempty) (p w : α → Fin r → ℝ)
    (dual d : Fin r → ℝ) (z : Fin r → ℤ)
    (hp : ∀ a ∈ s, ∀ i, 0 ≤ p a i ∧ p a i ≤ q)
    (hw : ∀ a ∈ s, ∀ i, |w a i| ≤ 2)
    (hz : ∀ i, |(z i : ℝ)| ≤ q / 32)
    (hc : ∀ i, (z i : ℝ) / (2 * (r : ℝ) * q) = dual i + d i)
    (hd : ∀ i, |d i| ≤ 1 / (4 * (r : ℝ) * q))
    (hperiod : ∀ a ∈ s, ∃ n : ℤ, pairing (p a) dual = n) :
    let M := (2 * (r : ℝ) * q) ^ r
    let t := fun a => pairing (fun i => p a i + w a i)
      (fun i => (z i : ℝ) / (2 * (r : ℝ) * q))
    (s.card : ℝ) / (4 * M) ≤ fibreMass s t M ∧ fibreMass s t M ≤ (s.card : ℝ) / M := by
  let x : Fin r → ℝ := fun i => (z i : ℝ) / (2 * (r : ℝ) * q)
  let t : α → ℝ := fun a => pairing (fun i => p a i + w a i) x
  let residual : α → ℝ := fun a => pairing (p a) d + pairing (w a) x
  let center := pairing (fun _ => q / 2) d
  dsimp only
  have hphases : ∀ a ∈ s, phase (t a) = phase (residual a) := by
    intro a ha
    obtain ⟨n, hn⟩ := hperiod a ha
    have heq : t a = pairing (p a) dual + residual a := by
      dsimp only [t, residual, pairing]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (p a i + w a i) * x i = p a i * dual i + (p a i * d i + w a i * x i)
      have hxi : x i = dual i + d i := hc i
      rw [hxi]
      ring
    rw [heq, hn, phase_add, phase_int, one_mul]
  have hm : fibreMass s t ((2 * (r : ℝ) * q) ^ r) =
      fibreMass s residual ((2 * (r : ℝ) * q) ^ r) := by
    unfold fibreMass
    rw [Finset.sum_congr rfl hphases]
  change _ ≤ fibreMass s t _ ∧ fibreMass s t _ ≤ _
  rw [hm]
  apply fibreMass_bounds s residual center _ hs (by positivity)
  intro a ha
  change |pairing (p a) d + pairing (w a) x - center| ≤ _
  rw [add_sub_right_comm]
  have ha₁ := rounding_phase_bound hr q hq (p a) d (hp a ha) hd
  have ha₂ := disturbance_phase_bound hr q hq (w a) z (hw a ha) hz
  exact (abs_add_le _ _).trans (by linarith)

end Qatlib.Papers.SchmidtV05.ApproxFibre
