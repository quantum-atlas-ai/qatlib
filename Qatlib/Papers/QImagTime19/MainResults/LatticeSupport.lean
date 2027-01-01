/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Lattice neighborhoods and fixed marginal targets

The neighborhoods preceding Eqs. (28) and (34) of [QImagTime19] use the
Manhattan distance in a d-dimensional lattice. We count actual sites in
closed neighborhoods by a union of integer boxes. The example on three
sites concerns the volume estimate, without ruling out a smaller circuit.
The marginal target in Eq. (38) refers to the specified sites of the input.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LatticeSupport

open Matrix LocalSupport

variable {N d : ℕ}

/-- Manhattan distance in the integer lattice. -/
def manhattan (x y : Fin d → ℤ) : ℕ := ∑ i, (x i - y i).natAbs

/-- Closed lattice ball intersected with the actual register. -/
def ball (p : Fin N ↪ (Fin d → ℤ)) (i : Fin N) (v : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j => (manhattan (p j) (p i) : ℝ) ≤ v

/-- Union of the neighborhoods around every site touched by one term. -/
def neighborhood (p : Fin N ↪ (Fin d → ℤ)) (sites : Finset (Fin N))
    (v : ℝ) : Finset (Fin N) :=
  sites.biUnion fun i => ball p i v

/-- Membership tests the distance to at least one selected site. -/
theorem mem_neighborhood {p : Fin N ↪ (Fin d → ℤ)} {sites : Finset (Fin N)}
    {v : ℝ} {j : Fin N} :
    j ∈ neighborhood p sites v ↔
      ∃ i ∈ sites, (manhattan (p j) (p i) : ℝ) ≤ v := by
  simp [neighborhood, ball]

/-- Nonnegative radii include the original support. -/
theorem subset_neighborhood (p : Fin N ↪ (Fin d → ℤ)) (sites : Finset (Fin N))
    {v : ℝ} (hv : 0 ≤ v) : sites ⊆ neighborhood p sites v := by
  intro i hi
  exact mem_neighborhood.mpr ⟨i,hi,by simpa [manhattan] using hv⟩

private theorem offset_bound {p : Fin N ↪ (Fin d → ℤ)} {i j : Fin N} {v : ℝ}
    (hj : j ∈ ball p i v) (a : Fin d) :
    (p j a - p i a).natAbs ≤ ⌊v⌋₊ := by
  have h : manhattan (p j) (p i) ≤ ⌊v⌋₊ :=
    Nat.le_floor (Finset.mem_filter.mp hj).2
  exact (Finset.single_le_sum (fun b _ => Nat.zero_le (p j b - p i b).natAbs)
    (Finset.mem_univ a)).trans h

/-- Each integer coordinate has at most twice the rounded-down radius
plus one possible values, including the center. -/
theorem ball_card (p : Fin N ↪ (Fin d → ℤ)) (i : Fin N) (v : ℝ) :
    (ball p i v).card ≤ (2 * ⌊v⌋₊ + 1)^d := by
  let f : ball p i v → Fin d → Fin (2 * ⌊v⌋₊ + 1) :=
    fun j a => ⟨(p j.val a - p i a + (⌊v⌋₊ : ℤ)).toNat, by
      have h := offset_bound j.property a
      omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply p.injective
    funext a
    have hx := offset_bound x.property a
    have hy := offset_bound y.property a
    have he := congrArg Fin.val (congrFun h a)
    dsimp [f] at he
    omega
  simpa using Fintype.card_le_of_injective f hf

/-- A union of integer boxes bounds the support size even when the
original sites are disconnected or their neighborhoods overlap. -/
theorem neighborhood_card (p : Fin N ↪ (Fin d → ℤ)) (sites : Finset (Fin N)) (v : ℝ) :
    (neighborhood p sites v).card ≤ sites.card * (2 * ⌊v⌋₊ + 1)^d := by
  calc
    _ ≤ ∑ i ∈ sites, (ball p i v).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ sites, (2 * ⌊v⌋₊ + 1)^d :=
      Finset.sum_le_sum fun i _ => ball_card p i v
    _ = _ := by simp

/-- A gate supported on the actual neighborhood fits the corresponding
qubit budget in the older model. -/
theorem gate_budget {V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (p : Fin N ↪ (Fin d → ℤ)) (sites : Finset (Fin N)) (v : ℝ)
    (hV : LocalUnitary (splitSites (neighborhood p sites v)) V) :
    ActsOnAtMost (sites.card * (2 * ⌊v⌋₊ + 1)^d) V :=
  sites_budget _ hV (neighborhood_card p sites v)

/-- The consecutive integer positions of a three-site chain. -/
def line : Fin 3 ↪ (Fin 1 → ℤ) where
  toFun i _ := i.val
  inj' := by
    intro i j h
    have he : (i.val : ℤ) = j.val := congrFun h 0
    exact Fin.ext (Int.ofNat_injective he)

/-- For a single supported site, radius one and dimension one, the
closed neighborhood has three sites, exceeding the volume k times vᵈ. -/
theorem line_counterexample :
    (neighborhood line {1} 1).card = 3 ∧
    (({1} : Finset (Fin 3)).card : ℝ) * (1 : ℝ)^1 <
      (neighborhood line {1} 1).card := by
  have he : neighborhood line {1} 1 = Finset.univ := by
    ext j
    simp only [mem_neighborhood, Finset.mem_singleton, exists_eq_left, Finset.mem_univ,
      iff_true]
    fin_cases j <;> norm_num [line, manhattan]
  simp [he]

/-- Retain the selected physical sites and trace out exactly the complement. -/
def marginal (S : Finset (Fin N)) (ψ : State (Fin N → Bool)) :
    Matrix (S → Bool) (S → Bool) ℂ :=
  let e := (splitSites S).trans (Equiv.prodComm _ _)
  partialTraceRight ((pureDensity ψ).submatrix e.symm e.symm)

/-- Computing the selected marginal from its amplitude matrix uses the
selected sites as rows and the remaining sites as columns. -/
theorem marginal_eq (S : Finset (Fin N)) (ψ : State (Fin N → Bool)) :
    marginal S ψ =
      reduced (amplitude ((splitSites S).trans (Equiv.prodComm _ _)) ψ) :=
  (reduced_eq _ _).symm

/-- The local accuracy target of Eq. (38) for a specified connectivity
predicate, with the cutoff counting sites in the original register. -/
def MarginalsWithin (connected : Finset (Fin N) → Prop)
    (ψ φ : State (Fin N → Bool)) (s : ℕ) (ε : ℝ) : Prop :=
  ∀ S, connected S → S.card ≤ s → traceDist (marginal S ψ) (marginal S φ) ≤ ε

/-- A region containing s sites indexes 2^s computational basis vectors. -/
theorem marginal_size (S : Finset (Fin N)) :
    Fintype.card (S → Bool) = 2 ^ S.card := by simp

end Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
