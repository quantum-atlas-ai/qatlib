/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LayerCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Excursions in an integer band of Hamming weights

A run succeeds at weight k and is stopped upon leaving [k,v].
Averaging the one-bit transitions proves that its probability is
constant on each Hamming layer. Later results account separately
for every possible reentry from above v.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Finset
variable {n k v : ℕ} {H : ℕ → ℝ}

/-- Real observables on strings obtained from one value per layer. -/
def lift (f : ℕ → ℝ) (z : Bits n) := f (hammingWeight z)

/-- Transition of the projected weight under a uniformly proposed site. -/
def projected (n : ℕ) (H : ℕ → ℝ) (b : Bath) (f : ℕ → ℝ) (w : ℕ) :=
  ((w:ℝ)*propose H b w (w-1) f + ((n:ℝ)-w)*propose H b w (w+1) f)/n

private theorem proposal (H : ℕ → ℝ) (b : Bath) (f : ℕ → ℝ) (z : Bits n) (i : Fin n) :
    propose (lift H) b z (flip i z) (lift f) =
      (bitToNat (z i):ℝ)*propose H b (hammingWeight z) (hammingWeight z-1) f +
      (1-(bitToNat (z i):ℝ))*propose H b (hammingWeight z) (hammingWeight z+1) f := by
  have h := flip_weight i z
  cases hi : z i with
  | false =>
    simp [hi,bitToNat] at h
    simp [bitToNat,propose,lift,h]
  | true =>
    simp [hi,bitToNat] at h
    have hh : hammingWeight (flip i z) = hammingWeight z-1 := by omega
    simp [bitToNat,propose,lift,hh]

/-- The projected transition equals the original bit transition on
every lifted observable, including at the boundary layers. -/
theorem projection (H : ℕ → ℝ) (b : Bath) (f : ℕ → ℝ) (z : Bits n) :
    uniformStep H b (lift f) z = projected n H b f (hammingWeight z) := by
  change (∑ i, propose (lift H) b z (flip i z) (lift f))/n = _
  simp only [proposal,sum_add_distrib,← sum_mul,active,inactive,projected]

/-- The continuation probability of an excursion killed when it
leaves the band. A visit at the starting or last point counts. -/
def excursion (n : ℕ) (H : ℕ → ℝ) (k v : ℕ) : List Bath → ℕ → ℝ
  | [], w => if w=k then 1 else 0
  | b::l, w => if w=k then 1 else if k<w ∧ w≤v then
      projected n H b (excursion n H k v l) w else 0

/-- The lifted probability uses the true number of sites. -/
def visit (H : ℕ → ℝ) (k v : ℕ) (l : List Bath) (z : Bits n) :=
  excursion n H k v l (hammingWeight z)

/-- A run starts at the target. -/
theorem immediate (H : ℕ → ℝ) (k v : ℕ) (l : List Bath) (z : Bits n)
    (hz : hammingWeight z=k) : visit H k v l z = 1 := by
  cases l <;> simp [visit,excursion,hz]

/-- Outside the band the killed process contributes no probability. -/
theorem outside (H : ℕ → ℝ) (l : List Bath) (z : Bits n)
    (hkv : k ≤ v) (hz : ¬(k ≤ hammingWeight z ∧ hammingWeight z ≤ v)) :
    visit H k v l z = 0 := by
  have hh : hammingWeight z ≠ k := by omega
  have hu : ¬(k < hammingWeight z ∧ hammingWeight z ≤ v) := by omega
  cases l <;> simp only [visit,excursion,ite_eq_right hh,ite_eq_right hu]

/-- In the active band the next action is exactly a uniform Metropolis step. -/
theorem active_step (H : ℕ → ℝ) (b : Bath) (l : List Bath) (z : Bits n)
    (hz : k < hammingWeight z ∧ hammingWeight z ≤ v) :
    visit H k v (b::l) z = uniformStep H b (visit H k v l) z := by
  rw [visit,excursion,ite_eq_right hz.1.ne',ite_eq_left hz]
  exact (projection H b (excursion n H k v l) z).symm

/-- The excursion probability lies in the unit interval. -/
theorem visit_bounds (hn : 0 < n) (H : ℕ → ℝ) (k v : ℕ) (l : List Bath) (z : Bits n) :
    visit H k v l z ∈ Set.Icc (0:ℝ) 1 := by
  induction l generalizing z with
  | nil =>
    rw [visit,excursion]
    split <;> simp
  | cons b l ih =>
    by_cases hh : k < hammingWeight z ∧ hammingWeight z ≤ v
    · rw [active_step _ _ _ _ hh]
      exact uniform_bounded hn H b _ ih z
    rw [visit,excursion,ite_eq_right hh]
    split <;> simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
