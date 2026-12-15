/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.CosetStates.BicharacterPairing

/-!
# Success lower bounds from bounded fibers

An upper bound on fiber size gives a lower bound on the normalized square-root
fiber sum, including modulo-block and globally injective cases.
-/

@[expose] public section

set_option autoImplicit false

open Finset Qatlib.Concepts.SemidirectHSP.BicharacterPairing

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.FiberSuccess

/-- Sqrt multiplication sqrt sum lower bound cast. -/
lemma sqrtMul_sqrtSum_ge_cast {q1 q2 m L : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2)
    (hfib : ∀ w : ZMod q1 × ZMod q2, eta M1 M2 x w ≤ L) :
    Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x ≥ ((m : ℕ) : ℝ) := by
  have hsum : sqrtSum M1 M2 x
      = ∑ w : ZMod q1 × ZMod q2, Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) := rfl
  have h1 : ∀ w : ZMod q1 × ZMod q2,
      ((eta M1 M2 x w : ℕ) : ℝ)
        ≤ Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) * Real.sqrt (((L : ℕ) : ℝ)) := by
    intro w
    have hpos : (0 : ℝ) ≤ ((eta M1 M2 x w : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : ((eta M1 M2 x w : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := Nat.cast_le.mpr (hfib w)
    have hsq : ((eta M1 M2 x w : ℕ) : ℝ) ^ 2
        ≤ ((eta M1 M2 x w : ℕ) : ℝ) * ((L : ℕ) : ℝ) := by
      rw [pow_two]
      exact le_trans (mul_le_mul_of_nonneg_right hle hpos) (by rw [mul_comm])
    calc ((eta M1 M2 x w : ℕ) : ℝ)
        = Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ) * ((L : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) * Real.sqrt (((L : ℕ) : ℝ)) :=
          Real.sqrt_mul hpos _
  rw [hsum, Finset.mul_sum, ge_iff_le]
  calc ((m : ℕ) : ℝ) = (∑ w : ZMod q1 × ZMod q2, ((eta M1 M2 x w : ℕ) : ℝ)) := by
        rw [← Nat.cast_sum, sum_eta_eq_card]
    _ ≤ (∑ w : ZMod q1 × ZMod q2,
          Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) * Real.sqrt (((L : ℕ) : ℝ))) :=
        Finset.sum_le_sum (fun w _ => h1 w)
    _ = (∑ w : ZMod q1 × ZMod q2,
          Real.sqrt (((L : ℕ) : ℝ)) * Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ))) :=
        Finset.sum_congr rfl (fun w _ => mul_comm _ _)

/-- Sqrt sum square lower bound multiplication. -/
lemma sqrtSum_sq_ge_mul {q1 q2 m L p : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (_hp : 0 < p) (hLp : L * p = m)
    (hfib : ∀ w : ZMod q1 × ZMod q2, eta M1 M2 x w ≤ L) :
    (sqrtSum M1 M2 x) ^ 2 ≥ (((m * p : ℕ) : ℝ)) := by
  have hLne : L ≠ 0 := by
    intro hc
    rw [hc, Nat.zero_mul] at hLp
    exact (NeZero.ne m) hLp.symm
  have hLpos : 0 < L := Nat.pos_of_ne_zero hLne
  have hsnn : (0 : ℝ) ≤ sqrtSum M1 M2 x := by
    rw [show sqrtSum M1 M2 x
        = ∑ w : ZMod q1 × ZMod q2, Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) from rfl]
    exact Finset.sum_nonneg (fun w _ => Real.sqrt_nonneg _)
  have hkey := sqrtMul_sqrtSum_ge_cast M1 M2 x hfib
  have hrL : (0 : ℝ) ≤ Real.sqrt (((L : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hsq2 : (((m : ℕ) : ℝ)) ^ 2
      ≤ (Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x) ^ 2 :=
    sq_le_sq' (le_trans (neg_nonpos.mpr (mul_nonneg hrL hsnn)) (Nat.cast_nonneg _)) hkey
  have hexpand : (Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x) ^ 2
      = ((L : ℕ) : ℝ) * (sqrtSum M1 M2 x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hmp : (((m : ℕ) : ℝ)) = (((L : ℕ) : ℝ)) * (((p : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul, hLp]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hLpos)
  calc ((L : ℕ) : ℝ) * (((m * p : ℕ) : ℝ))
      = ((m : ℕ) : ℝ) ^ 2 := by
        rw [Nat.cast_mul, hmp]; ring
    _ ≤ (Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x) ^ 2 := hsq2
    _ = ((L : ℕ) : ℝ) * (sqrtSum M1 M2 x) ^ 2 := hexpand

/-- Qx finset. -/
def QxFinset {q1 q2 : ℕ} [NeZero q1] [NeZero q2] :
    Finset (ZMod q1 × ZMod q2) :=
  Finset.univ.filter (fun x : ZMod q1 × ZMod q2 =>
    Nat.Coprime q1 x.1.val ∧ Nat.Coprime q2 x.2.val)

/-- Cardinality coprime filter zmod. -/
lemma card_coprime_filter_zmod {q : ℕ} [NeZero q] :
    (Finset.univ.filter (fun x : ZMod q => Nat.Coprime q x.val)).card
      = Nat.totient q := by
  have hrw : Nat.totient q
      = (Finset.range q |>.filter (fun a => Nat.Coprime q a)).card :=
    Nat.totient_eq_card_coprime q
  have hcongr : (Finset.range q |>.filter (fun a => Nat.Coprime q a)).card
      = (Finset.univ.filter (fun x : ZMod q => Nat.Coprime q x.val)).card := by
    refine Finset.card_bij (α := ℕ) (β := ZMod q)
      (s := (Finset.range q).filter (fun a => Nat.Coprime q a))
      (t := Finset.univ.filter (fun x : ZMod q => Nat.Coprime q x.val))
      (fun (a : ℕ) (_ : a ∈ (Finset.range q).filter (fun a => Nat.Coprime q a)) =>
        ((a : ZMod q))) ?_ ?_ ?_
    · intro a ha
      have hlt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_cast_of_lt hlt]
      exact (Finset.mem_filter.mp ha).2
    · intro a ha b hb hab
      have hlt_a : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hlt_b : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      rw [ZMod.natCast_eq_natCast_iff] at hab
      have hab2 : a % q = b % q := hab
      rwa [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hab2
    · intro x hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x),
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
      refine ZMod.val_injective q ?_
      rw [ZMod.val_natCast q x.val]
      exact Nat.mod_eq_of_lt (ZMod.val_lt x)
  rw [hrw, hcongr]

/-- Cardinality qx finset. -/
lemma card_QxFinset {q1 q2 : ℕ} [NeZero q1] [NeZero q2] :
    (QxFinset (q1 := q1) (q2 := q2)).card = Nat.totient q1 * Nat.totient q2 := by
  set S1 : Finset ℕ := (Finset.range q1).filter (fun a => Nat.Coprime q1 a) with hS1def
  set S2 : Finset ℕ := (Finset.range q2).filter (fun a => Nat.Coprime q2 a) with hS2def
  have hphi1 : S1.card = Nat.totient q1 := (Nat.totient_eq_card_coprime q1).symm
  have hphi2 : S2.card = Nat.totient q2 := (Nat.totient_eq_card_coprime q2).symm

  have himg : (Finset.image
      (fun a : ℕ × ℕ => ((a.1 : ZMod q1), (a.2 : ZMod q2))) (S1 ×ˢ S2))
      = QxFinset (q1 := q1) (q2 := q2) := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hax⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
      have lt1 : a.1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
      have lt2 : a.2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp ha2).1
      have hmem : ((a.1 : ZMod q1), (a.2 : ZMod q2))
          ∈ (Finset.univ : Finset (ZMod q1 × ZMod q2)).filter
              (fun y : ZMod q1 × ZMod q2 =>
                Nat.Coprime q1 y.1.val ∧ Nat.Coprime q2 y.2.val) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
        · rw [ZMod.val_cast_of_lt lt1]
          exact (Finset.mem_filter.mp ha1).2
        · rw [ZMod.val_cast_of_lt lt2]
          exact (Finset.mem_filter.mp ha2).2
      rw [← hax]
      exact hmem
    · intro hx
      obtain ⟨_hmemx, hcx⟩ :=
        Finset.mem_filter.mp (show x ∈ (Finset.univ : Finset (ZMod q1 × ZMod q2)).filter
          (fun y : ZMod q1 × ZMod q2 =>
            Nat.Coprime q1 y.1.val ∧ Nat.Coprime q2 y.2.val) from hx)
      obtain ⟨hc1, hc2⟩ := hcx
      have m1 : x.1.val ∈ S1 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x.1), hc1⟩
      have m2 : x.2.val ∈ S2 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x.2), hc2⟩
      refine ⟨(x.1.val, x.2.val), Finset.mem_product.mpr ⟨m1, m2⟩, ?_⟩
      rw [ZMod.natCast_val x.1, ZMod.cast_id, ZMod.natCast_val x.2, ZMod.cast_id]
  have hinj : Set.InjOn (fun a : ℕ × ℕ => ((a.1 : ZMod q1), (a.2 : ZMod q2)))
      ↑(S1 ×ˢ S2) := by
    intro a ha b hb hab
    have hlt1 : a.1 < q1 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).1
    have hlt2 : b.1 < q1 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).1
    have hlt3 : a.2 < q2 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
    have hlt4 : b.2 < q2 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
    have e1 : ((a.1 : ZMod q1)) = ((b.1 : ZMod q1)) := congrArg Prod.fst hab
    have e2 : ((a.2 : ZMod q2)) = ((b.2 : ZMod q2)) := congrArg Prod.snd hab
    have n1 : a.1 = b.1 :=
      Eq.trans (ZMod.val_cast_of_lt hlt1).symm
        (Eq.trans (congrArg ZMod.val e1) (ZMod.val_cast_of_lt hlt2))
    have n2 : a.2 = b.2 :=
      Eq.trans (ZMod.val_cast_of_lt hlt3).symm
        (Eq.trans (congrArg ZMod.val e2) (ZMod.val_cast_of_lt hlt4))
    exact Prod.ext n1 n2
  calc (QxFinset (q1 := q1) (q2 := q2)).card
      = (Finset.image (fun a : ℕ × ℕ => ((a.1 : ZMod q1), (a.2 : ZMod q2)))
          (S1 ×ˢ S2)).card := by rw [himg]
    _ = (S1 ×ˢ S2).card := Finset.card_image_of_injOn hinj
    _ = S1.card * S2.card := Finset.card_product S1 S2
    _ = Nat.totient q1 * Nat.totient q2 := by rw [hphi1, hphi2]

/-- Fiber bound. -/
def FiberBound (q1 q2 m L : ℕ) [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) : Prop :=
  ∀ x ∈ QxFinset (q1 := q1) (q2 := q2),
    ∀ w : ZMod q1 × ZMod q2, eta M1 M2 x w ≤ L

/-- Psucc formula lower bound of fiber bound. -/
theorem psuccFormula_ge_of_fiberBound {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : 0 < p) (hLp : L * p = m) (hfib : FiberBound q1 q2 m L M1 M2) :
    psuccFormula M1 M2 ≥ Prop41_bound q1 q2 p := by
  have hQxsub : (QxFinset (q1 := q1) (q2 := q2)) ⊆ (Finset.univ : Finset (ZMod q1 × ZMod q2)) :=
    Finset.subset_univ (QxFinset (q1 := q1) (q2 := q2))
  have hsum : ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ)
      ≤ (∑ x : ZMod q1 × ZMod q2, (sqrtSum M1 M2 x) ^ 2) := by
    calc ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ)
        = (∑ _x ∈ QxFinset (q1 := q1) (q2 := q2), (((m * p : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_QxFinset]
          push_cast
          ring
      _ ≤ (∑ x ∈ QxFinset (q1 := q1) (q2 := q2), (sqrtSum M1 M2 x) ^ 2) :=
          Finset.sum_le_sum
            (fun x hx => sqrtSum_sq_ge_mul M1 M2 x hp hLp (hfib x hx))
      _ ≤ (∑ x ∈ (Finset.univ : Finset (ZMod q1 × ZMod q2)),
            (sqrtSum M1 M2 x) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hQxsub
            (fun x _ _ => sq_nonneg _)
  have hq1 : q1 ≠ 0 := NeZero.ne q1
  have hq2 : q2 ≠ 0 := NeZero.ne q2
  have hm : m ≠ 0 := NeZero.ne m
  have hC2pos : (0 : ℝ) < (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (pow_ne_zero 2 (Nat.mul_ne_zero hq1 hq2)))
  have hCpos : (0 : ℝ) < ((q1 * q2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq1) (Nat.pos_of_ne_zero hq2))
  have hC2mpos : (0 : ℝ) < ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ)) :=
    Nat.cast_pos.mpr (Nat.mul_pos
      (Nat.pos_of_ne_zero (pow_ne_zero 2 (Nat.mul_ne_zero hq1 hq2)))
      (Nat.pos_of_ne_zero hm))
  calc (((Nat.totient q1 * Nat.totient q2 * p : ℕ) : ℝ))
        / (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ)
      = ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ)
          / ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ)) := by
        have hC2ne : (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hC2pos
        have hC2mne : ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ)) ≠ 0 := ne_of_gt hC2mpos
        rw [div_eq_div_iff hC2ne hC2mne]
        push_cast
        ring
    _ = ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ))⁻¹
          * ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ) :=
        div_eq_inv_mul (((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ))
          ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ))
    _ ≤ ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ))⁻¹
          * (∑ x : ZMod q1 × ZMod q2, (sqrtSum M1 M2 x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = psuccFormula M1 M2 := rfl

/-- Turn the modulo-block fiber bound into a normalized success lower bound. -/
theorem success_lower_bound_of_modulo_fibers {q1 q2 m L p : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : 0 < p) (hLp : L * p = m) (hfib : FiberBound q1 q2 m L M1 M2) :
    Prop41_statement M1 M2 p :=
  psuccFormula_ge_of_fiberBound M1 M2 hp hLp hfib

/-- Euler totient multiplication upper bound of upper bound. -/
theorem totient_mul_le_of_le {q1 q2 m p : ℕ} [NeZero q1] [NeZero q2] (hp : p ≤ m) :
    Nat.totient q1 * Nat.totient q2 * p ≤ q1 * q2 * m := by
  have h1 : Nat.totient q1 ≤ q1 := Nat.totient_le q1
  have h2 : Nat.totient q2 ≤ q2 := Nat.totient_le q2
  calc Nat.totient q1 * Nat.totient q2 * p ≤ q1 * q2 * p := by gcongr
    _ ≤ q1 * q2 * m := by gcongr

/-- Global injectivity yields a success lower bound. -/
theorem success_lower_bound_of_global_injective {q1 q2 m p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hinj : ∀ x : ZMod q1 × ZMod q2, Function.Injective (wOf M1 M2 x))
    (hp : p ≤ m) :
    Prop41_statement M1 M2 p := by
  have hq1 : q1 ≠ 0 := NeZero.ne q1
  have hq2 : q2 ≠ 0 := NeZero.ne q2
  have hCpos : (0 : ℝ) < ((q1 * q2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq1) (Nat.pos_of_ne_zero hq2))
  have hC2pos : (0 : ℝ) < (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (pow_ne_zero 2 (Nat.mul_ne_zero hq1 hq2)))
  show psuccFormula M1 M2 ≥ Prop41_bound q1 q2 p
  rw [psuccFormula_eq_of_injective M1 M2 hinj, Prop41_bound, ge_iff_le,
    div_le_div_iff₀ hC2pos hCpos]

  have h3 : Nat.totient q1 * Nat.totient q2 * p * (q1 * q2)
      ≤ m * ((q1 * q2) ^ 2) := by
    calc Nat.totient q1 * Nat.totient q2 * p * (q1 * q2)
        ≤ q1 * q2 * m * (q1 * q2) :=
          Nat.mul_le_mul_right (q1 * q2) (totient_mul_le_of_le hp)
      _ = m * ((q1 * q2) ^ 2) := by ring
  have h3c : (((Nat.totient q1 * Nat.totient q2 * p * (q1 * q2) : ℕ) : ℝ))
      ≤ (((m * ((q1 * q2) ^ 2) : ℕ) : ℝ)) := Nat.cast_le.mpr h3
  simpa only [Nat.cast_mul, Nat.cast_pow] using h3c

end Qatlib.Concepts.SemidirectHSP.FiberSuccess
