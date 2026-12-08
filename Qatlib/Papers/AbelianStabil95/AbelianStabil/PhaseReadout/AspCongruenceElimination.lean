/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCountedColumnPass

@[expose] public section

/-!
# A bounded elimination step for one stabilizer congruence

[Kitaev1995], Section 4. Adjoin a character coordinate to each
current lattice generator and use Euclidean elimination to keep
exactly the combinations whose character is an integer.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.IntWordFraming.WordFraming
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Evaluate the integer linear form corresponding to one rational row. -/
def aspModularForm {k : ℕ} (r v : AspLattice k) : ℤ :=
  ∑ j, v j * r j

/-- Attach the character residue in the last coordinate of every generator. -/
def aspCongruenceRows {k : ℕ} (D : ℕ) (B : Fin k → AspLattice k) (r : AspLattice k) :
    Matrix (Fin k) (Fin (k+1)) ℤ :=
  fun j => Fin.snoc (B j) (aspModularForm r (B j) % (D : ℤ))

/-- The character of a generator combination is the same combination
of the generator characters. -/
private theorem asp_form_sum {k : ℕ} (B : Fin k → AspLattice k) (r f : AspLattice k) :
    aspModularForm r (∑ j, f j • B j) = ∑ j, f j * aspModularForm r (B j) := by
  simp only [aspModularForm, Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Replacing each generator character by its residue changes the
character of any combination by a modulus multiple. -/
private theorem asp_form_residue_dvd {k : ℕ} (D : ℕ) (B : Fin k → AspLattice k)
    (r f : AspLattice k) :
    (D : ℤ) ∣ (∑ j, f j * aspModularForm r (B j)) -
      ∑ j, f j * (aspModularForm r (B j) % (D : ℤ)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  refine ⟨f j * (aspModularForm r (B j) / (D : ℤ)), ?_⟩
  have h := Int.emod_add_mul_ediv (aspModularForm r (B j)) (D : ℤ)
  calc
    _ = f j * (aspModularForm r (B j) - aspModularForm r (B j) % (D : ℤ)) := by ring
    _ = _ := by linarith [congrArg (fun x => f j * x) h]

/-- The augmented rows with the designated modulus row have zero
last coordinate exactly over the old lattice members which meet the
new congruence. -/
theorem asp_congruence_lift_iff {k : ℕ} (D : ℕ) (B : Fin k → AspLattice k)
    (r v : AspLattice k) :
    Fin.snoc v 0 ∈ aspGeneratorLattice (aspPivotRows D (aspCongruenceRows D B r)) ↔
      v ∈ aspGeneratorLattice B ∧ (D : ℤ) ∣ aspModularForm r v := by
  let A := aspPivotRows D (aspCongruenceRows D B r)
  have hzero : A 0 = Fin.snoc (0 : AspLattice k) (D : ℤ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (((D : ℤ) • (Pi.single (Fin.last k) 1 : AspLattice (k+1))) (Fin.last k)) = _
      simp
    · change (((D : ℤ) • (Pi.single (Fin.last k) 1 : AspLattice (k+1))) j.castSucc) = _
      have hne : j.castSucc ≠ Fin.last k := by
        intro he
        have hv : j.val = k := congrArg Fin.val he
        exact j.isLt.ne hv
      simp [hne]
  have hrow (j : Fin k) : A j.succ = Fin.snoc (B j) (aspModularForm r (B j) % (D : ℤ)) := rfl
  have hprefix (f : Fin (k+1) → ℤ) (j : Fin k) :
      (∑ i, f i • A i) j.castSucc = (∑ i : Fin k, f i.succ • B i) j := by
    simp only [Fin.sum_univ_succ, hzero, Pi.smul_apply, Fin.snoc_castSucc,
      Pi.zero_apply, smul_zero, zero_add, Finset.sum_apply, hrow]
  have hlast (f : Fin (k+1) → ℤ) :
      (∑ i, f i • A i) (Fin.last k) =
        f 0 * (D : ℤ) + ∑ i : Fin k, f i.succ * (aspModularForm r (B i) % (D : ℤ)) := by
    simp only [Fin.sum_univ_succ, hzero, Pi.smul_apply, Fin.snoc_last,
      Finset.sum_apply, hrow, Int.zsmul_eq_mul]
  change Fin.snoc v 0 ∈ aspGeneratorLattice A ↔ _
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (asp_generator_lattice_iff A _).mp h
    let g : AspLattice k := fun j => f j.succ
    have hg : ∑ j, g j • B j = v := by
      funext j
      rw [← hprefix f j, hf, Fin.snoc_castSucc]
    have hv := congrFun hf (Fin.last k)
    rw [hlast, Fin.snoc_last] at hv
    refine ⟨(asp_generator_lattice_iff B v).mpr ⟨g,hg⟩, ?_⟩
    rw [← hg, asp_form_sum]
    have hr : (D : ℤ) ∣ ∑ i : Fin k, g i * (aspModularForm r (B i) % (D : ℤ)) :=
      ⟨-f 0, by change (∑ i : Fin k, f i.succ * (aspModularForm r (B i) % (D : ℤ))) = _; linarith⟩
    have hd := dvd_add (asp_form_residue_dvd D B r g) hr
    simpa only [sub_add_cancel] using hd
  · rintro ⟨h,hd⟩
    obtain ⟨g,hg⟩ := (asp_generator_lattice_iff B v).mp h
    rw [← hg, asp_form_sum] at hd
    have hr := dvd_sub hd (asp_form_residue_dvd D B r g)
    simp only [sub_sub_cancel] at hr
    obtain ⟨z,hz⟩ := hr
    let f : Fin (k+1) → ℤ := Fin.cons (-z) g
    apply (asp_generator_lattice_iff A _).mpr
    refine ⟨f, ?_⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast, Fin.snoc_last]
      simp only [f, Fin.cons_zero, Fin.cons_succ, hz]
      ring
    · rw [hprefix, Fin.snoc_castSucc]
      simpa only [f, Fin.cons_succ] using congrFun hg i

/-- Run one counted last-coordinate pass and retain its
zero-last-coordinate projection. -/
def aspCongruenceColumns {k : ℕ} (D : ℕ) (B : Fin k → AspLattice k) (r : AspLattice k) :
    Matrix (Fin k) (Fin k) ℤ × ℕ :=
  let A := aspPivotRows D (aspCongruenceRows D B r)
  let T := (List.finRange k).foldl (aspCountedColumnStep (Fin.last k)) (A,0)
  (aspPrefixRows T.1,T.2)

/-- The actual counted pass returns exactly the intersection of
the previous generator lattice with the new modular character equation. -/
theorem asp_congruence_columns_correct {k : ℕ} (D : ℕ) (hpos : 0 < D)
    (B : Fin k → AspLattice k) (r v : AspLattice k) :
    v ∈ aspGeneratorLattice (aspCongruenceColumns D B r).1 ↔
      v ∈ aspGeneratorLattice B ∧ (D : ℤ) ∣ aspModularForm r v := by
  let A := aspPivotRows D (aspCongruenceRows D B r)
  let p := Fin.last k
  let R := (columnReduce p A).value
  have he : ((List.finRange k).foldl (aspCountedColumnStep p) (A,0)).1 = R :=
    asp_counted_column_fold_values p _ ⟨A,1,1⟩ 0
  have hR : aspGeneratorLattice R = aspGeneratorLattice A := asp_reduce_column_lattice A p
  have hsent : A 0 p = (D : ℤ) := by
    change (((D : ℤ) • (Pi.single (Fin.last k) 1 : AspLattice (k+1))) (Fin.last k)) = _
    simp
  have hp : R 0 p ≠ 0 := by
    intro h
    have hd : (0 : ℤ) ∣ A 0 p :=
      ((columnReduce_dvd_iff p A 0).mpr (by change 0 ∣ R 0 p; rw [h])) 0
    rw [hsent, zero_dvd_iff] at hd
    exact (ne_of_gt (show (0 : ℤ) < D by exact_mod_cast hpos)) hd
  have hz : ∀ i : Fin k, R i.succ p = 0 := (columnReduce_correct p A).2
  change v ∈ aspGeneratorLattice (aspPrefixRows
    ((List.finRange k).foldl (aspCountedColumnStep p) (A,0)).1) ↔ _
  rw [he, asp_prefix_lattice_iff R hp hz v, hR]
  exact asp_congruence_lift_iff D B r v

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
