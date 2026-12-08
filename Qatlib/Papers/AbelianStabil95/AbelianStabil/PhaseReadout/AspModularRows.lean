/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspStabilizerKernel
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# Bounded modular input for the source lattice recovery

[Kitaev1995], Sections 1 and 4. Clearing the denominators of the
decoded rational coordinate table produces a common modular
system. The modulus divides the order of the orbit, and all
integer coefficients lie in its residue range. The modular
solution lattice contains the modulus times each coordinate
vector, giving bounded input to lattice normal form computation.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Compute the common modulus directly from the rational output
table by taking the least common multiple of the reduced denominators. -/
def aspRowModulus {k m : ℕ} (b : Fin m → Fin k → ℚ) : ℕ :=
  (Finset.univ : Finset (Fin m × Fin k)).lcm fun t => (b t.1 t.2).den

/-- The integer row coefficient obtained by clearing the reduced denominator. -/
def aspModularRow {k m : ℕ} (b : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) : ℤ :=
  (b i j).num * (↑(aspRowModulus b / (b i j).den) : ℤ)

/-- The common modulus of any finite rational table is positive. -/
theorem asp_row_modulus_pos {k m : ℕ} (b : Fin m → Fin k → ℚ) : 0 < aspRowModulus b := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun p _ => (b p.1 p.2).den_ne_zero)

/-- Each integer coefficient is exactly the corresponding rational
coordinate times the common modulus. -/
theorem asp_modular_row_cast {k m : ℕ} (b : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) :
    (aspModularRow b i j : ℚ) = (aspRowModulus b : ℚ) * b i j := by
  let x := b i j
  let d := aspRowModulus b
  have hd : x.den ∣ d :=
    Finset.dvd_lcm (f := fun t : Fin m × Fin k => (b t.1 t.2).den) (Finset.mem_univ (i,j))
  have he : ((d/x.den : ℕ) : ℚ) * (x.den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have h₀ : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  change (((x.num * (↑(d/x.den) : ℤ)) : ℤ) : ℚ) = (d : ℚ)*x
  calc
    _ = (x.num : ℚ)*((d/x.den : ℕ) : ℚ) := by push_cast; rfl
    _ = (d : ℚ)*((x.num : ℚ)/(x.den : ℚ)) := by
      rw [← he, mul_assoc, mul_comm (x.den : ℚ), div_mul_cancel₀ _ h₀, mul_comm]
    _ = _ := by rw [Rat.num_div_den]

/-- An integral rational dot product is exactly one modular row condition. -/
theorem asp_modular_row_iff {k m : ℕ} (b : Fin m → Fin k → ℚ) (i : Fin m) (g : AspLattice k) :
    (∃ z : ℤ, (∑ j : Fin k, (g j : ℚ)*b i j) = (z : ℚ)) ↔
      (aspRowModulus b : ℤ) ∣ ∑ j : Fin k, g j * aspModularRow b i j := by
  let d := aspRowModulus b
  let u : ℤ := ∑ j : Fin k, g j * aspModularRow b i j
  let v : ℚ := ∑ j : Fin k, (g j : ℚ)*b i j
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (asp_row_modulus_pos b).ne'
  have hu : (u : ℚ) = (d : ℚ)*v := by
    unfold u d v
    push_cast
    simp_rw [asp_modular_row_cast, ← mul_assoc, mul_comm (_ : ℚ) (aspRowModulus b : ℚ), mul_assoc]
    rw [Finset.mul_sum]
  change (∃ z : ℤ, v = z) ↔ (d : ℤ) ∣ u
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z, ?_⟩
    rw [hz] at hu
    exact_mod_cast hu
  · rintro ⟨z,hz⟩
    refine ⟨z, mul_left_cancel₀ hd ?_⟩
    have hcast : (u : ℚ) = (d : ℚ)*(z : ℚ) := by exact_mod_cast hz
    exact hu.symm.trans hcast

/-- A coordinate phase denominator divides the order of the actual orbit. -/
theorem asp_source_label_den_dvd {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) (j : Fin k) :
    (aspSourceCharacterLabel a χ j).den ∣ Fintype.card (AspSourceQuotient k a) := by
  let p := Classical.choose (asp_source_coordinate_root a χ j)
  let q := Fintype.card (AspSourceQuotient k a)
  have h : Rat.divInt (p.val : ℤ) (q : ℤ) = aspSourceCharacterLabel a χ j := by
    change _ = (p.val : ℚ)/(q : ℚ)
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [← h]
  exact_mod_cast Rat.den_dvd (p.val : ℤ) (q : ℤ)

/-- For true decoded characters the common modular input has
modulus at most the capacity of the actual source binary register. -/
theorem asp_source_modulus_le {k m n : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (e : I ↪ Reg n) (χ : Fin m → AddChar (AspSourceQuotient k a) ℂ) :
    let b := fun i j => aspSourceCharacterLabel a (χ i) j
    aspRowModulus b ∣ Fintype.card (AspSourceQuotient k a) ∧
      aspRowModulus b ≤ 2^n := by
  let b := fun i j => aspSourceCharacterLabel a (χ i) j
  have h : aspRowModulus b ∣ Fintype.card (AspSourceQuotient k a) := by
    apply Finset.lcm_dvd
    rintro ⟨i,j⟩ _
    exact asp_source_label_den_dvd a (χ i) j
  exact ⟨h, (Nat.le_of_dvd Fintype.card_pos h).trans (asp_source_quotient_card k n e a)⟩

/-- A generating family of decoded labels produces the true
bounded modular system for the original action stabilizer. -/
theorem asp_source_modular_stabilizer {k m n : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (e : I ↪ Reg n) (χ : Fin m → AddChar (AspSourceQuotient k a) ℂ)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) :
    let b := fun i j => aspSourceCharacterLabel a (χ i) j
    let d := aspRowModulus b
    0 < d ∧ d ≤ 2^n ∧
      (∀ i j, 0 ≤ aspModularRow b i j ∧ aspModularRow b i j < (d : ℤ)) ∧
      (∀ g : AspLattice k, g +ᵥ a = a ↔
        ∀ i, (d : ℤ) ∣ ∑ j : Fin k, g j * aspModularRow b i j) ∧
      (∀ g : AspLattice k, ((d : ℤ) • g) +ᵥ a = a) := by
  let b := fun i j => aspSourceCharacterLabel a (χ i) j
  let d := aspRowModulus b
  have hd : 0 < d := asp_row_modulus_pos b
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hstab (g : AspLattice k) : g +ᵥ a = a ↔
      ∀ i, (d : ℤ) ∣ ∑ j : Fin k, g j * aspModularRow b i j := by
    rw [asp_source_stabilizer_congruences a χ hgen g]
    exact forall_congr' fun i => asp_modular_row_iff b i g
  refine ⟨hd, (asp_source_modulus_le a e χ).2, ?_, hstab, ?_⟩
  · intro i j
    obtain ⟨h₀,h₁⟩ := asp_source_label_range a (χ i) j
    have hc := asp_modular_row_cast b i j
    have hnonneg : (0 : ℚ) ≤ (aspModularRow b i j : ℚ) := by
      rw [hc]
      exact mul_nonneg hdQ.le h₀
    have hpos : (aspModularRow b i j : ℚ) < (d : ℚ) := by
      rw [hc]
      simpa only [mul_one] using mul_lt_mul_of_pos_left h₁ hdQ
    exact ⟨by exact_mod_cast hnonneg, by exact_mod_cast hpos⟩
  · intro g
    apply (hstab ((d : ℤ) • g)).2
    intro i
    refine ⟨∑ j : Fin k, g j * aspModularRow b i j, ?_⟩
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_assoc, Finset.mul_sum]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
