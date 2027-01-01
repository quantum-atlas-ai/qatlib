/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SampleRatio
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two witness families around a cube vertex

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- The sites reached from the center using exactly the named coordinates. -/
def sites (x : Bits n) (J : Finset (Fin n)) : Finset (Bits n) :=
  J.map ⟨fun i => turn i x,turn_injective x⟩

/-- Distinct selected bits give one position each. -/
theorem sites_card (x : Bits n) (J : Finset (Fin n)) :
    (sites x J).card = J.card := by simp [sites]

/-- The center is not among these neighbors. -/
theorem outside_sites (x : Bits n) (J : Finset (Fin n)) : x ∉ sites x J := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
  exact turn_ne i x hi

/-- Condition on the k−1 bits or the k bits in Lemma 2. -/
theorem sites_occupied (M : Finset (Bits n)) (π : Equiv.Perm (Bits n)) (x : Bits n)
    (J : Finset (Fin n)) :
    occupied M (sites x J) π ↔ ∀ i ∈ J, π.symm (turn i x) ∈ M := by
  constructor
  · exact fun h i hi => h (turn i x) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro h y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
    exact h i hi

/-- The first event p includes the center and k−1 distinct neighbors. -/
def centered (M : Finset (Bits n)) (k : ℕ) (π : Equiv.Perm (Bits n)) :=
  ∃ (x : Bits n) (J : Finset (Fin n)), J.card = k-1 ∧ π.symm x ∈ M ∧
    ∀ i ∈ J, π.symm (turn i x) ∈ M

/-- The second event q prescribes k neighbors and makes no demand on the center. -/
def crowded (M : Finset (Bits n)) (k : ℕ) (π : Equiv.Perm (Bits n)) :=
  ∃ (x : Bits n) (J : Finset (Fin n)), J.card = k ∧ ∀ i ∈ J, π.symm (turn i x) ∈ M

/-- Fraction of the input cube occupied by a fixed set. -/
def density (M : Finset (Bits n)) := (M.card:ℝ)/(2:ℝ)^n

/-- There are 2^n choices of center and exactly n choose l choices of a bit set. -/
theorem patterns (M : Finset (Bits n)) (l k : ℕ)
    (B : Bits n → Finset (Fin n) → Finset (Bits n))
    (hB : ∀ x J, J.card = l → (B x J).card = k) :
    chance (fun π => ∃ (x : Bits n) (J : Finset (Fin n)),
      J.card = l ∧ occupied M (B x J) π) ≤
      (2:ℝ)^n*n.choose l*(density M)^k := by
  let T := Finset.powersetCard l (Finset.univ : Finset (Fin n))
  let E := fun (π : Equiv.Perm (Bits n)) x =>
    ∃ J : Finset (Fin n), J.card = l ∧ occupied M (B x J) π
  refine (chance_union Finset.univ E ?_).trans ?_
  · rintro π ⟨x,hx⟩
    exact ⟨x,Finset.mem_univ _,hx⟩
  have row (x : Bits n) :
      chance (fun π => E π x) ≤ ∑ _j ∈ T, (density M)^k := by
    refine (chance_union T (fun π J => occupied M (B x J) π) ?_).trans ?_
    · rintro π ⟨J,hj,he⟩
      exact ⟨J,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hj⟩,he⟩
    apply Finset.sum_le_sum
    intro J hj
    have h := without_replacement M (B x J)
    rw [hB x J (Finset.mem_powersetCard.mp hj).2,size_bits,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  refine (Finset.sum_le_sum (fun x _ => row x)).trans_eq ?_
  simp [T,mul_assoc]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
