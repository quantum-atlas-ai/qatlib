/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryProperties
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Clock and input penalties at the adiabatic endpoints

In [AharonovEtAl2007Adiabatic], §3.1.1, zero clock-penalty energy
forces support on unary clock strings. Zero input-penalty energy
then forces the computational register to be zero at time zero.
The initial-clock penalty forces the clock itself to be zero, giving
the unique initial ground state in Claim 3.2.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A binary string with no adjacent rise from zero to one is a unary
clock configuration. -/
theorem legal_clock_of_no_rise {L : ℕ} (hL : 2 ≤ L) (c : ClockBasis L)
    (hm : ∀ i : Fin (L - 1), ¬ (c ⟨i.val, by omega⟩ = 0 ∧
      c ⟨i.val + 1, by omega⟩ = 1)) :
    ∃ t : Fin (L + 1), c = legalClock L t.val := by
  classical
  have hback (j : ℕ) (hj : j < L) (i : ℕ) (hij : i ≤ j)
      (h : c ⟨j, hj⟩ = 1) : c ⟨i, by omega⟩ = 1 := by
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact h
    | succ j ih =>
      by_cases he : i = j + 1
      · subst i
        exact h
      · have hj' : j < L := by omega
        have hn : c ⟨j, hj'⟩ ≠ 0 :=
          fun h0 => hm ⟨j, by omega⟩ ⟨h0, h⟩
        have hv := (c ⟨j, hj'⟩).isLt
        have hnv : (c ⟨j, hj'⟩).val ≠ 0 := fun h0 => hn (Fin.ext h0)
        exact ih hj' (by omega) (Fin.ext (by change (c ⟨j, hj'⟩).val = 1; omega))
  by_cases he : ∃ k : ℕ, ∃ hk : k < L, c ⟨k, hk⟩ = 0
  · let k := Nat.find he
    obtain ⟨hk, hc⟩ := Nat.find_spec he
    refine ⟨⟨k, by dsimp [k]; omega⟩, ?_⟩
    funext i
    change c i = if i.val < k then 1 else 0
    by_cases hi : i.val < k
    · rw [ite_eq_left hi]
      have hn : c i ≠ 0 := fun h0 => Nat.find_min he hi ⟨i.isLt, h0⟩
      have hv := (c i).isLt
      have hnv : (c i).val ≠ 0 := fun h0 => hn (Fin.ext h0)
      exact Fin.ext (by change (c i).val = 1; omega)
    · rw [ite_eq_right hi]
      have hn : c i ≠ 1 := by
        intro h1
        have h := hback i.val i.isLt k (by omega) h1
        exact (by decide : (0 : Fin 2) ≠ 1) (hc.symm.trans h)
      have hv := (c i).isLt
      have hnv : (c i).val ≠ 1 := fun h1 => hn (Fin.ext h1)
      exact Fin.ext (by change (c i).val = 0; omega)
  · refine ⟨⟨L, Nat.lt_succ_self L⟩, ?_⟩
    funext i
    change c i = if i.val < L then 1 else 0
    rw [ite_eq_left i.isLt]
    have hn : c i ≠ 0 := fun h0 => he ⟨i.val, i.isLt, h0⟩
    have hv := (c i).isLt
    have hnv : (c i).val ≠ 0 := fun h0 => hn (Fin.ext h0)
    exact Fin.ext (by change (c i).val = 1; omega)

/-- A coordinate selected by a projection must vanish when the
projected vector has zero Rayleigh expression. -/
theorem coordinate_zero_of_rayleigh_proj_zero {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] (v : Vector I)
    (h : rayleigh (basisProj P) v = 0) (i : I) (hi : P i) :
    v i = 0 := by
  rw [rayleigh_basisProj] at h
  have hnonneg (j : I) (_ : j ∈ Finset.univ) :
      0 ≤ if P j then Complex.normSq (v j) else 0 := by
    split_ifs with hj
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp (by simpa only [ite_eq_left hi] using hz)

/-- The clock penalty is nonnegative on every vector. -/
theorem clock_penalty_nonnegative (n L : ℕ) (hL : 2 ≤ L) :
    IsPositive (Hclock n L hL) :=
  IsPositive.finset_sum _ (fun _ _ => basisProj_isPositive _)

/-- The input penalty is nonnegative on every vector. -/
theorem input_penalty_nonnegative (n L : ℕ) (hL : 2 ≤ L) :
    IsPositive (Hinput n L hL) :=
  IsPositive.finset_sum _ (fun _ _ => basisProj_isPositive _)

/-- Every nonzero coordinate of a zero-clock-energy vector has a legal
unary clock. -/
theorem legal_support_of_clock_penalty_zero {n L : ℕ} (hL : 2 ≤ L)
    (v : Vector (TotalBasis n L)) (h : rayleigh (Hclock n L hL) v = 0)
    (x : TotalBasis n L) (hx : v x ≠ 0) :
    ∃ t : Fin (L + 1), x.2 = legalClock L t.val := by
  unfold Hclock at h
  rw [rayleigh_finset_sum] at h
  apply legal_clock_of_no_rise hL
  intro i hi
  let P (j : Fin (L - 1)) (p : TotalBasis n L) :=
    p.2 ⟨j.val, by omega⟩ = 0 ∧ p.2 ⟨j.val + 1, by omega⟩ = 1
  have hn (j : Fin (L - 1)) (_ : j ∈ Finset.univ) :
      0 ≤ rayleigh (basisProj (P j)) v := basisProj_isPositive (P j) v
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).1 h i (Finset.mem_univ i)
  exact hx (coordinate_zero_of_rayleigh_proj_zero (P i) v hz x hi)

/-- At a clock configuration whose first bit is zero, zero input
energy forces all nonzero coordinates to have all-zero computational
input. -/
theorem zero_input_of_input_penalty_zero {n L : ℕ} (hL : 2 ≤ L)
    (v : Vector (TotalBasis n L)) (h : rayleigh (Hinput n L hL) v = 0)
    (x : TotalBasis n L) (hc : x.2 ⟨0, by omega⟩ = 0) (hx : v x ≠ 0) :
    x.1 = fun _ => 0 := by
  unfold Hinput at h
  rw [rayleigh_finset_sum] at h
  let P (j : Fin n) (p : TotalBasis n L) := p.1 j = 1 ∧ p.2 ⟨0, by omega⟩ = 0
  have hn (j : Fin n) (_ : j ∈ Finset.univ) :
      0 ≤ rayleigh (basisProj (P j)) v := basisProj_isPositive (P j) v
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).1 h i (Finset.mem_univ i)
  have h1 : x.1 i ≠ 1 :=
    fun hi => hx (coordinate_zero_of_rayleigh_proj_zero (P i) v hz x ⟨hi, hc⟩)
  have hv := (x.1 i).isLt
  have hn1 : (x.1 i).val ≠ 1 := fun hi => h1 (Fin.ext hi)
  exact Fin.ext (by change (x.1 i).val = 0; omega)

/-- At a nonzero coordinate of a zero-initial-clock-energy vector,
the first clock bit is zero. -/
private theorem first_bit_of_initial_clock_penalty_zero {n L : ℕ} (hL : 2 ≤ L)
    (v : Vector (TotalBasis n L)) (h : rayleigh (Hclockinit n L hL) v = 0)
    (x : TotalBasis n L) (hx : v x ≠ 0) : x.2 ⟨0, by omega⟩ = 0 := by
  let i : Fin L := ⟨0, by omega⟩
  let P (p : TotalBasis n L) : Prop := p.2 i = 1
  change rayleigh (basisProj P) v = 0 at h
  have hn : x.2 i ≠ 1 :=
    fun h1 => hx (coordinate_zero_of_rayleigh_proj_zero P v h x h1)
  have hv := (x.2 i).isLt
  have hn1 : (x.2 i).val ≠ 1 := fun h1 => hn (Fin.ext h1)
  exact Fin.ext (by change (x.2 i).val = 0; omega)

/-- A vector of zero energy for the initial Hamiltonian is supported
only at the all-zero total configuration. -/
theorem initial_zero_energy_support {n L : ℕ} (hL : 2 ≤ L) (v : Vector (TotalBasis n L))
    (h : rayleigh (Hinit n L hL).mat v = 0) (x : TotalBasis n L) (hx : v x ≠ 0) :
    x = ((fun _ => 0), fun _ => 0) := by
  change rayleigh (Hclockinit n L hL + Hinput n L hL + Hclock n L hL) v = 0 at h
  rw [rayleigh_add, rayleigh_add] at h
  have hclockInitNonneg : 0 ≤ rayleigh (Hclockinit n L hL) v := by
    unfold Hclockinit
    exact basisProj_isPositive _ v
  have hinNonneg := input_penalty_nonnegative n L hL v
  have hclNonneg := clock_penalty_nonnegative n L hL v
  have hinit : rayleigh (Hclockinit n L hL) v = 0 := by linarith
  have hin : rayleigh (Hinput n L hL) v = 0 := by linarith
  have hcl : rayleigh (Hclock n L hL) v = 0 := by linarith
  have hfirst := first_bit_of_initial_clock_penalty_zero hL v hinit x hx
  obtain ⟨t, ht⟩ := legal_support_of_clock_penalty_zero hL v hcl x hx
  have htime : t.val = 0 := by
    by_contra h
    have hh := congrFun ht ⟨0, by omega⟩
    have hpos : 0 < t.val := by omega
    simp only [hfirst, legalClock, hpos, ite_eq_left] at hh
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  refine Prod.ext (zero_input_of_input_penalty_zero hL v hin x hfirst hx) ?_
  ext i
  simp [ht, legalClock, htime]

/-- If two normalized vectors are scalar multiples, the scalar has
squared modulus one. -/
theorem normSq_phase_of_normalized {I : Type} [Fintype I] (u v : Vector I) (z : ℂ)
    (hu : IsNormalized u) (hv : IsNormalized v) (h : v = z • u) :
    Complex.normSq z = 1 := by
  change normSq u = 1 at hu
  change normSq v = 1 at hv
  have hnorm : normSq (z • u) = Complex.normSq z * normSq u := by
    simp only [normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]
  rwa [h, hnorm, hu, mul_one] at hv

/-- Claim 3.2 of [AharonovEtAl2007Adiabatic]. The all-zero configuration
is the unique ground state up to phase for the initial Hamiltonian. -/
theorem initial_unique_ground {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    HasUniqueGroundState (Hinit n L hL) := by
  have hzero : IsGroundVector (Hinit n L hL) (zeroTotal n L) := by
    rw [← gamma_zero n L gates]
    exact gamma0_isGroundVector n L hL gates
  refine ⟨zeroTotal n L, hzero, ?_⟩
  intro v hv
  have hray : rayleigh (Hinit n L hL).mat (zeroTotal n L) = 0 := by
    rw [← gamma_zero n L gates]
    exact rayleigh_Hinit_gamma0 n L hL gates
  have hV : rayleigh (Hinit n L hL).mat v = 0 := by
    have hle := hv.2 (zeroTotal n L) hzero.1
    rw [hray] at hle
    exact le_antisymm hle (Hinit_isPositive n L hL v)
  let z := v ((fun _ => 0), fun _ => 0)
  have h : v = z • zeroTotal n L := by
    ext x
    by_cases hx : x = ((fun _ => 0), fun _ => 0)
    · subst x
      simp [z, zeroTotal]
    · have hvx : v x = 0 := by
        by_contra hnx
        exact hx (initial_zero_energy_support hL v hV x hnx)
      simp [zeroTotal, hx, hvx]
  exact ⟨z, normSq_phase_of_normalized _ _ z hzero.1 hv.1 h, h⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
