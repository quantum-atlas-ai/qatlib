/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCongruenceCanonical

@[expose] public section

/-!
# Arithmetic bounds for successive character intersections

[Kitaev1995], Section 4. Each new character starts with a
canonical basis whose entries fit the common modulus. The
integer elimination and remainder normalization have uniform
polynomial arithmetic bounds in the table and modulus sizes.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Positive pivots dividing the modulus and canonical remainders
bound every magnitude in a normalized basis by that modulus. -/
theorem asp_canonical_entry_abs_le {k D : ℕ} (hp : 0 < D)
    (B : Fin k → AspLattice k)
    (hdiag : ∀ j, 0 < B j j ∧ B j j ∣ (D : ℤ))
    (hbelow : ∀ j i, j < i → B j i = 0)
    (habove : ∀ j i, i < j → 0 ≤ B j i ∧ B j i < B i i) :
    ∀ j i, (B j i).natAbs ≤ D := by
  have hD : (0 : ℤ) < D := by exact_mod_cast hp
  have hdiagD (j : Fin k) : B j j ≤ D := Int.le_of_dvd hD (hdiag j).2
  intro j i
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h : (↑(B j i).natAbs : ℤ) ≤ (D : ℤ) := by
      rw [Int.natAbs_of_nonneg (habove j i hij).1]
      exact (habove j i hij).2.le.trans (hdiagD i)
    exact_mod_cast h
  · have h : (↑(B i i).natAbs : ℤ) ≤ (D : ℤ) := by
      rw [Int.natAbs_of_nonneg (hdiag i).1.le]
      exact hdiagD i
    exact_mod_cast h
  · simp [hbelow j i hji]

/-- The augmented character rows have entries bounded by the
modulus when the previous canonical generators do. -/
private theorem asp_congruence_input_bound {k : ℕ} (D : ℕ) (hp : 0 < D)
    (B : Fin k → AspLattice k) (r : AspLattice k)
    (hB : ∀ j i, (B j i).natAbs ≤ D) (j i : Fin (k+1)) :
    (aspPivotRows D (aspCongruenceRows D B r) j i).natAbs ≤ D := by
  refine Fin.cases ?_ (fun s => ?_) j
  · change ((((D : ℤ) • (Pi.single (Fin.last k) 1 : AspLattice (k+1))) i)).natAbs ≤ D
    by_cases h : i = Fin.last k
    · subst i
      simp
    · simp [h]
  · change ((@Fin.snoc k (fun _ => ℤ) (B s) (aspModularForm r (B s) % (D : ℤ))) i).natAbs ≤ D
    refine Fin.lastCases ?_ (fun l => ?_) i
    · rw [Fin.snoc_last]
      have hn : (0 : ℤ) < D := by exact_mod_cast hp
      have hs : (↑(aspModularForm r (B s) % (D : ℤ)).natAbs : ℤ) ≤ (D : ℤ) := by
        rw [Int.natAbs_of_nonneg (Int.emod_nonneg _ hn.ne')]
        exact (Int.emod_lt_of_pos _ hn).le
      exact_mod_cast hs
    · rw [Fin.snoc_castSucc]
      exact hB s l

/-- The character restriction costs at most two times the modulus bit
length plus two Euclidean divisions per old basis column. The same
bound from the counted pass applies to every prefix. -/
theorem asp_congruence_columns_budget {k : ℕ} (D n : ℕ) (hp : 0 < D) (hD : D ≤ 2^n)
    (B : Fin k → AspLattice k) (r : AspLattice k)
    (hB : ∀ j i, (B j i).natAbs ≤ D) :
    let K := aspCongruenceColumns D B r
    K.2 ≤ k*(2*(n+1)+2) ∧
      ∀ j i, (K.1 j i).natAbs.size ≤ n+(n+2)*k+1 := by
  let A := aspPivotRows D (aspCongruenceRows D B r)
  obtain ⟨hc, hb⟩ := asp_counted_column_prefix_bit_budget n (Fin.last k) A
    (fun j i => (asp_congruence_input_bound D hp B r hB j i).trans hD) (List.finRange k)
  simp only [List.length_finRange] at hc hb
  exact ⟨hc, fun j i => hb j.succ i.castSucc⟩

/-- A uniform upper bound on the counted divisions of one character
step, including each final descending remainder normalization. -/
def aspCongruenceDivisionBudget (k n : ℕ) : ℕ :=
  k*(2*(n+1)+2) + k*(k+k^2)*(2*(n+1)+2) + k^2

/-- The actual character update satisfies the per-row division
bound and a polynomial bit bound for every remainder normalization
entry and its corresponding quotients. -/
theorem asp_congruence_step_budget {k : ℕ} (D n : ℕ) (hp : 0 < D) (hD : D ≤ 2^n)
    (S : (Fin k → AspLattice k) × ℕ) (r : AspLattice k)
    (hB : ∀ j i, (S.1 j i).natAbs ≤ D) :
    let K := aspCongruenceColumns D S.1 r
    let T := (aspEliminateModularColumns D k k K.1).1
    let W := n+(n+2)*(k+k^2)+1
    (aspCongruenceCanonicalStep D S r).2 ≤ S.2 + aspCongruenceDivisionBudget k n ∧
    ∀ j w, w ∈ aspUpperTrace T j.val (T j) → ∀ i,
      (w i).natAbs.size ≤ W+(W+1)*j.val+1 ∧
      ∀ z : ℤ, (w i / z).natAbs.size ≤ W+(W+1)*j.val+1 := by
  let K := aspCongruenceColumns D S.1 r
  let T := (aspEliminateModularColumns D k k K.1).1
  let W := n+(n+2)*(k+k^2)+1
  have hK := (asp_congruence_columns_budget D n hp hD S.1 r hB).1
  obtain ⟨hT, hW⟩ := asp_modular_elimination_budget D n hp hD k k K.1
  change ∀ j i, (T j i).natAbs.size ≤ W at hW
  have hval (j i : Fin k) : (T j i).natAbs ≤ 2^W := (Nat.size_le.mp (hW j i)).le
  have hN : (∑ j : Fin k, j.val) ≤ k^2 := by
    calc
      _ ≤ ∑ _ : Fin k, k := Finset.sum_le_sum (fun j _ => j.isLt.le)
      _ = _ := by simp [pow_two]
  change S.2+K.2+(aspEliminateModularColumns D k k K.1).2+∑ j : Fin k, j.val ≤
    S.2+aspCongruenceDivisionBudget k n ∧ _
  refine ⟨?_, fun j w hw i => asp_upper_trace_bit_bound T W j.val hval (T j) (hval j) w hw i⟩
  change K.2 ≤ k*(2*(n+1)+2) at hK
  change (aspEliminateModularColumns D k k K.1).2 ≤ k*(k+k^2)*(2*(n+1)+2) at hT
  unfold aspCongruenceDivisionBudget
  omega

/-- Repeating the actual bounded character updates preserves the
canonical entry bound and adds the per-row division costs. -/
theorem asp_congruence_fold_budget {k : ℕ} (D n : ℕ) (hp : 0 < D) (hD : D ≤ 2^n)
    (rs : List (AspLattice k)) (S : (Fin k → AspLattice k) × ℕ)
    (hM : ∀ v : AspLattice k, (D : ℤ) • v ∈ aspGeneratorLattice S.1)
    (hB : ∀ j i, (S.1 j i).natAbs ≤ D) :
    (rs.foldl (aspCongruenceCanonicalStep D) S).2 ≤
      S.2+rs.length*aspCongruenceDivisionBudget k n := by
  induction rs generalizing S with
  | nil => simp
  | cons r rs ih =>
    let T := aspCongruenceCanonicalStep D S r
    obtain ⟨hTp,hTb,hTa,hT⟩ := asp_congruence_canonical_step_correct D hp S r hM
    have hMT (v : AspLattice k) : (D : ℤ) • v ∈ aspGeneratorLattice T.1 :=
      (hT _).mpr ⟨hM v, asp_modular_form_smul_dvd D r v⟩
    have hBT := asp_canonical_entry_abs_le hp T.1 hTp hTb hTa
    have hcost := (asp_congruence_step_budget D n hp hD S r hB).1
    change T.2 ≤ S.2+aspCongruenceDivisionBudget k n at hcost
    have hrest := ih T hMT hBT
    change (rs.foldl (aspCongruenceCanonicalStep D) T).2 ≤
      S.2+(rs.length+1)*aspCongruenceDivisionBudget k n
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- From the denominator-cleared measured table, the actual
Smith-free algorithm has a polynomial number of Euclidean and
normalization divisions. This counts these operations, rather
than treating each integer division as one bit operation. -/
theorem asp_congruence_canonical_budget {k m : ℕ} (b : Fin m → Fin k → ℚ)
    (n : ℕ) (hD : aspRowModulus b ≤ 2^n) :
    (aspCongruenceCanonical b).2 ≤ m*aspCongruenceDivisionBudget k n := by
  let D := aspRowModulus b
  let I : Fin k → AspLattice k := fun j => Pi.single j 1
  have hp := asp_row_modulus_pos b
  have hB (j i : Fin k) : (I j i).natAbs ≤ D := by
    by_cases hij : i = j
    · subst j
      simpa [I] using (show 1 ≤ D from hp)
    · simp [I, hij]
  simpa only [aspCongruenceCanonical, List.length_ofFn, Nat.zero_add] using
    asp_congruence_fold_budget D n hp hD (List.ofFn (aspModularRow b)) (I,0)
      (fun v => asp_identity_generators_mem _) hB

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
