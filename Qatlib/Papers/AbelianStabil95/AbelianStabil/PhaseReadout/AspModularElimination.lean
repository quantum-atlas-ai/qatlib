/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspResidueGenerators
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCountedColumnPass
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspTriangularOutput

@[expose] public section

/-!
# Modulus-controlled column elimination for the source lattice

[Kitaev1995], Section 1. Precede every Euclidean pass by reducing
the generator entries modulo the supplied modulus and retaining
the modulus times the identity. The dimension decreases by one
in each pass. Every pass uses materialized row updates and counts
their quotient-remainder operations.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.IntWordFraming.WordFraming

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- One materialized Euclidean pass on a modulus-controlled list of rows. -/
def aspModularColumnPass {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin (d+1)) ℤ) :
    Matrix (Fin (t+(d+1)+1)) (Fin (d+1)) ℤ × ℕ :=
  let B := aspResidueGenerators D A
  let C := aspPivotRows D B
  (List.finRange (t+(d+1))).foldl (aspCountedColumnStep (Fin.last d)) (C,0)

/-- The materialized pass returns the same reduced rows as the
reversible Euclidean transformations on the bounded representatives. -/
theorem asp_modular_column_pass_values {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin (d+1)) ℤ) :
    (aspModularColumnPass D A).1 = aspLastReducedRows D (aspResidueGenerators D A) := by
  exact asp_counted_column_fold_values (Fin.last d) _ ⟨aspPivotRows D (aspResidueGenerators D A),1,1⟩ 0

/-- Perform the decreasing-dimension modular recursion and
record its total quotient-remainder count. -/
def aspEliminateModularColumns (D : ℕ) :
    (d t : ℕ) → Matrix (Fin t) (Fin d) ℤ → (Fin d → AspLattice d) × ℕ
  | 0, _, _ => (Fin.elim0,0)
  | d+1, t, A =>
    let R := aspModularColumnPass D A
    let B := aspEliminateModularColumns D d (t+(d+1)) (aspPrefixRows R.1)
    (Fin.snoc (fun j => Fin.snoc (B.1 j) 0) (aspPositivePivot (R.1 0)), R.2+B.2)

/-- Dimensional elimination of the bounded representatives preserves the input
lattice and gives an upper-triangular family with positive pivots dividing the modulus. -/
theorem asp_modular_elimination_correct (D : ℕ) (hpos : 0 < D) (d t : ℕ)
    (A : Matrix (Fin t) (Fin d) ℤ)
    (hD : ∀ v : AspLattice d, (D : ℤ) • v ∈ aspGeneratorLattice A) :
    let S := (aspEliminateModularColumns D d t A).1
    aspGeneratorLattice S = aspGeneratorLattice A ∧
      (∀ j, 0 < S j j ∧ S j j ∣ (D : ℤ)) ∧
      ∀ j i, j < i → S j i = 0 := by
  induction d generalizing t with
  | zero =>
    refine ⟨?_, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    ext v
    have hv : v = 0 := by ext i; exact Fin.elim0 i
    rw [hv]
    change (0 : AspLattice 0) ∈ aspGeneratorLattice (aspEliminateModularColumns D 0 t A).1 ↔
      0 ∈ aspGeneratorLattice A
    exact ⟨fun _ => (aspGeneratorLattice A).zero_mem,
      fun _ => (aspGeneratorLattice (aspEliminateModularColumns D 0 t A).1).zero_mem⟩
  | succ d ih =>
    let B := aspResidueGenerators D A
    let R := (aspModularColumnPass D A).1
    let S := (aspEliminateModularColumns D d (t+(d+1)) (aspPrefixRows R)).1
    let C : Fin (d+1) → AspLattice (d+1) :=
      Fin.snoc (fun j => Fin.snoc (S j) 0) (aspPositivePivot (R 0))
    change aspGeneratorLattice C = aspGeneratorLattice A ∧
      (∀ j : Fin (d+1), 0 < C j j ∧ C j j ∣ (D : ℤ)) ∧
      ∀ j i : Fin (d+1), j < i → C j i = 0
    have hValue : R = aspLastReducedRows D B := asp_modular_column_pass_values D A
    have hInv := asp_last_elimination_invariant D hpos B
      (asp_residue_generators_contains_modulus D A)
    change aspGeneratorLattice (aspLastReducedRows D B) = aspGeneratorLattice B ∧
      aspLastReducedRows D B 0 (Fin.last d) ≠ 0 ∧
      (∀ i : Fin (t+(d+1)), aspLastReducedRows D B i.succ (Fin.last d) = 0) ∧
      ∀ v : AspLattice d, (D : ℤ) • v ∈ aspGeneratorLattice
        (aspPrefixRows (aspLastReducedRows D B)) at hInv
    rw [← hValue] at hInv
    obtain ⟨hRB, hp, hzero, hPrefix⟩ := hInv
    obtain ⟨hS, hdiag, hbelow⟩ := ih (t+(d+1)) (aspPrefixRows R) hPrefix
    have hs : aspPivotRows D B 0 (Fin.last d) = (D : ℤ) := by
      change ((D : ℤ) • (Pi.single (Fin.last d) 1 : AspLattice (d+1))) (Fin.last d) = (D : ℤ)
      simp
    have hdvd : R 0 (Fin.last d) ∣ (D : ℤ) := by
      rw [hValue]
      change (columnReduce (Fin.last d) (aspPivotRows D B)).value 0 (Fin.last d) ∣ _
      rw [← hs]
      exact ((columnReduce_dvd_iff (Fin.last d) (aspPivotRows D B) _).mpr (dvd_refl _)) 0
    obtain ⟨hC, hCp, hCt⟩ := asp_assemble_cleared_columns R S hp hzero hdvd hS hdiag hbelow
    exact ⟨hC.trans (hRB.trans (asp_residue_generators_lattice D A hD)), hCp, hCt⟩

/-- The modulus row and every other starting row of the pass
fit the given coordinate magnitude limit. -/
private theorem asp_modular_pivot_entry_bound {t d : ℕ} (D : ℕ) (hD : 0 < D)
    (A : Matrix (Fin t) (Fin (d+1)) ℤ) (i : Fin (t+(d+1)+1)) (j : Fin (d+1)) :
    (aspPivotRows D (aspResidueGenerators D A) i j).natAbs ≤ D := by
  refine Fin.cases ?_ (fun r => ?_) i
  · change (((D : ℤ) • (Pi.single (Fin.last d) 1 : AspLattice (d+1))) j).natAbs ≤ D
    by_cases hj : j = Fin.last d
    · subst j
      simp
    · simp [hj]
  · exact asp_residue_generators_entry_bound D hD A r j

/-- The actual recursive modular passes have polynomial division
count and bit bounds when the modulus is at most `2^n`.
The bound is uniform in the values of the input generators.
Initial residue reduction and the preceding Smith algorithm
are separate arithmetic steps. -/
theorem asp_modular_elimination_budget (D n : ℕ) (hD : 0 < D) (hDn : D ≤ 2^n)
    (d t : ℕ) (A : Matrix (Fin t) (Fin d) ℤ) :
    let B := aspEliminateModularColumns D d t A
    B.2 ≤ d*(t+d^2)*(2*(n+1)+2) ∧
      ∀ i j, (B.1 i j).natAbs.size ≤ n+(n+2)*(t+d^2)+1 := by
  induction d generalizing t with
  | zero => exact ⟨Nat.zero_le _, fun i => Fin.elim0 i⟩
  | succ d ih =>
    let Q := 2*(n+1)+2
    let R := aspModularColumnPass D A
    let S := aspEliminateModularColumns D d (t+(d+1)) (aspPrefixRows R.1)
    let T : Fin (d+1) → AspLattice (d+1) :=
      Fin.snoc (fun j => Fin.snoc (S.1 j) 0) (aspPositivePivot (R.1 0))
    change R.2+S.2 ≤ (d+1)*(t+(d+1)^2)*Q ∧
      ∀ i j, (T i j).natAbs.size ≤ n+(n+2)*(t+(d+1)^2)+1
    have hA (i : Fin (t+(d+1)+1)) (j : Fin (d+1)) :
        (aspPivotRows D (aspResidueGenerators D A) i j).natAbs ≤ 2^n :=
      (asp_modular_pivot_entry_bound D hD A i j).trans hDn
    obtain ⟨hc, hb⟩ := asp_counted_column_prefix_bit_budget n (Fin.last d) _ hA
      (List.finRange (t+(d+1)))
    simp only [List.length_finRange] at hc hb
    change R.2 ≤ (t+(d+1))*Q at hc
    change ∀ i j, (R.1 i j).natAbs.size ≤ n+(n+2)*(t+(d+1))+1 at hb
    obtain ⟨hSc, hSb⟩ := ih (t+(d+1)) (aspPrefixRows R.1)
    change S.2 ≤ d*((t+(d+1))+d^2)*Q at hSc
    change ∀ i j, (S.1 i j).natAbs.size ≤ n+(n+2)*((t+(d+1))+d^2)+1 at hSb
    have ht : (t+(d+1))+d^2 ≤ t+(d+1)^2 := by nlinarith
    have hu : t+(d+1) ≤ t+(d+1)^2 := by nlinarith
    refine ⟨?_,?_⟩
    · calc
        _ ≤ (t+(d+1))*Q + d*((t+(d+1))+d^2)*Q := Nat.add_le_add hc hSc
        _ ≤ (t+(d+1)^2)*Q + d*(t+(d+1)^2)*Q :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hu)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
        _ = _ := by ring
    · intro i
      refine Fin.lastCases ?_ (fun r => ?_) i
      · intro j
        dsimp only [T]
        rw [Fin.snoc_last]
        have h := hb 0 j
        unfold aspPositivePivot
        split_ifs
        · simpa only [Pi.neg_apply, Int.natAbs_neg] using
            h.trans (by gcongr : n+(n+2)*(t+(d+1))+1 ≤ _)
        · exact h.trans (by gcongr)
      · intro j
        dsimp only [T]
        rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun c => ?_) j
        · simp
        · rw [Fin.snoc_castSucc]
          exact (hSb r c).trans (by gcongr)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
