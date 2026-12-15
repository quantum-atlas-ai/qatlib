/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Totient
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.CosetStates.DihedralEnsemble

/-!
# Bicharacter pairing and finite success formulas

Uses two finite cyclic characters to define a pairing. Orthogonality computes
the phase sums and eliminates the hidden label from the one-copy formula.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset Qatlib.Concepts.SemidirectHSP.DihedralEnsemble
  Qatlib.Concepts.SemidirectHSP.DihedralCosets

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.BicharacterPairing

/-- Bichar. -/
structure Bichar (q : ℕ) where
  chi : ZMod q → ZMod q → ℂ
  chi_zero : ∀ d, chi d 0 = 1
  chi_add : ∀ d u v, chi d (u + v) = chi d u * chi d v
  chi_add' : ∀ d e u, chi (d + e) u = chi d u * chi e u
  chi_nondegen : ∀ u, chi 1 u = 1 → u = 0
  chi_conj : ∀ d u, conj (chi d u) = chi d (-u)

/-- Bichar inequality zero. -/
lemma bichar_ne_zero {q : ℕ} (c : Bichar q) (d u : ZMod q) : c.chi d u ≠ 0 := by
  intro hc
  have h := c.chi_add d u (-u)
  rw [add_neg_cancel, c.chi_zero d, hc, zero_mul] at h
  exact one_ne_zero h

/-- Bichar inequality one of inequality zero. -/
lemma bichar_ne_one_of_ne_zero {q : ℕ} (c : Bichar q) {u : ZMod q} (hu : u ≠ 0) :
    c.chi 1 u ≠ 1 := fun hc => hu (c.chi_nondegen u hc)

/-- Bichar sum apply. -/
lemma bichar_sum_apply {q : ℕ} [NeZero q] (c : Bichar q) (u : ZMod q) :
    (∑ d : ZMod q, c.chi d u) = if u = 0 then ((q : ℕ) : ℂ) else 0 := by
  by_cases h : u = 0
  · subst h
    rw [ite_eq_left rfl, Finset.sum_congr rfl
      (fun (d : ZMod q) (_ : d ∈ Finset.univ) => c.chi_zero d), Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card]
  · rw [ite_eq_right h]
    have hne1 : c.chi 1 u ≠ 1 := bichar_ne_one_of_ne_zero c h
    have hshift : (∑ d : ZMod q, c.chi (d + 1) u) = (∑ d : ZMod q, c.chi d u) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ (fun _ => rfl)
    have hEq : (∑ d : ZMod q, c.chi d u) * c.chi 1 u = (∑ d : ZMod q, c.chi d u) := by
      rw [Finset.sum_mul, ← hshift, Finset.sum_congr rfl
        (fun (d : ZMod q) (_ : d ∈ Finset.univ) => (c.chi_add' d 1 u).symm)]
    rcases eq_or_ne (∑ d : ZMod q, c.chi d u) 0 with h0 | h0
    · rw [h0]
    · exfalso
      refine absurd (mul_right_cancel₀ h0 ?_) hne1
      calc c.chi 1 u * (∑ d : ZMod q, c.chi d u)
          = (∑ d : ZMod q, c.chi d u) := by rw [mul_comm]; exact hEq
        _ = 1 * (∑ d : ZMod q, c.chi d u) := (one_mul _).symm

/-- Pairing. -/
def pairing {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d w : ZMod q1 × ZMod q2) : ℂ := c1.chi d.1 w.1 * c2.chi d.2 w.2

/-- Pairing apply. -/
lemma pairing_apply {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d w : ZMod q1 × ZMod q2) :
    pairing c1 c2 d w = c1.chi d.1 w.1 * c2.chi d.2 w.2 := rfl

/-- Bichar multiplication conjugate. -/
lemma bichar_mul_conj {q : ℕ} (c : Bichar q) (d u v : ZMod q) :
    c.chi d u * conj (c.chi d v) = c.chi d (u - v) := by
  rw [c.chi_conj, ← c.chi_add, show u - v = u + -v from sub_eq_add_neg u v]

/-- Pairing multiplication conjugate. -/
lemma pairing_mul_conj {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d w v : ZMod q1 × ZMod q2) :
    pairing c1 c2 d w * conj (pairing c1 c2 d v) = pairing c1 c2 d (w - v) := by
  have h1 : c1.chi d.1 w.1 * conj (c1.chi d.1 v.1) = c1.chi d.1 (w.1 - v.1) :=
    bichar_mul_conj c1 d.1 w.1 v.1
  have h2 : c2.chi d.2 w.2 * conj (c2.chi d.2 v.2) = c2.chi d.2 (w.2 - v.2) :=
    bichar_mul_conj c2 d.2 w.2 v.2
  calc pairing c1 c2 d w * conj (pairing c1 c2 d v)
      = (c1.chi d.1 w.1 * conj (c1.chi d.1 v.1)) *
        (c2.chi d.2 w.2 * conj (c2.chi d.2 v.2)) := by
        rw [pairing_apply, pairing_apply, conj_mulD]; ring
    _ = c1.chi d.1 (w.1 - v.1) * c2.chi d.2 (w.2 - v.2) := by rw [h1, h2]
    _ = pairing c1 c2 d (w - v) := rfl

/-- Pairing multiplication conjugate self. -/
lemma pairing_mul_conj_self {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d u : ZMod q1 × ZMod q2) :
    pairing c1 c2 d u * conj (pairing c1 c2 d u) = (1 : ℂ) := by
  rw [pairing_mul_conj, show ((u : ZMod q1 × ZMod q2) - u) = 0 from sub_self u]
  show c1.chi d.1 0 * c2.chi d.2 0 = 1
  rw [c1.chi_zero, c2.chi_zero, mul_one]

/-- Bichar sum multiplication conjugate. -/
lemma bichar_sum_mul_conj {q : ℕ} [NeZero q] (c : Bichar q) (u v : ZMod q) :
    (∑ d : ZMod q, c.chi d u * conj (c.chi d v))
      = if u = v then ((q : ℕ) : ℂ) else 0 := by
  rw [Finset.sum_congr rfl
    (fun (d : ZMod q) (_ : d ∈ Finset.univ) => bichar_mul_conj c d u v),
    bichar_sum_apply c (u - v)]
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl, sub_self, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (fun hc : u - v = 0 => h (sub_eq_zero.mp hc))]

/-- Pairing split. -/
lemma pairing_split {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d : ZMod q1) (e : ZMod q2) (w v : ZMod q1 × ZMod q2) :
    (pairing c1 c2 (d, e) w * conj (pairing c1 c2 (d, e) v))
      = (c2.chi e w.2 * conj (c2.chi e v.2)) * (c1.chi d w.1 * conj (c1.chi d v.1)) := by
  show c1.chi d w.1 * c2.chi e w.2 * conj (c1.chi d v.1 * c2.chi e v.2)
      = (c2.chi e w.2 * conj (c2.chi e v.2)) * (c1.chi d w.1 * conj (c1.chi d v.1))
  rw [conj_mulD]; ring

/-- Sum pairing. -/
lemma sum_pairing {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (w v : ZMod q1 × ZMod q2) :
    (∑ d : ZMod q1 × ZMod q2, pairing c1 c2 d w * conj (pairing c1 c2 d v))
      = if w = v then (((q1 * q2 : ℕ) : ℂ)) else 0 := by
  have hinner : ∀ x : ZMod q1,
      (∑ y : ZMod q2, pairing c1 c2 (x, y) w * conj (pairing c1 c2 (x, y) v))
        = (c1.chi x w.1 * conj (c1.chi x v.1)) *
          (∑ y : ZMod q2, c2.chi y w.2 * conj (c2.chi y v.2)) := by
    intro x
    rw [Finset.sum_congr (M := ℂ) rfl
      (fun (y : ZMod q2) (_ : y ∈ Finset.univ) => pairing_split c1 c2 x y w v),
      ← Finset.sum_mul]
    exact mul_comm _ _
  rw [Fintype.sum_prod_type, Finset.sum_congr (M := ℂ) rfl
    (fun (x : ZMod q1) (_ : x ∈ Finset.univ) => hinner x), ← Finset.sum_mul,
    bichar_sum_mul_conj c2 w.2 v.2, bichar_sum_mul_conj c1 w.1 v.1]
  by_cases hwv : w = v
  · subst hwv
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← Nat.cast_mul]
  · rw [ite_eq_right hwv]
    rcases eq_or_ne w.1 v.1 with h1 | h1
    · rcases eq_or_ne w.2 v.2 with h2 | h2
      · exfalso
        have hz : (w - v) = 0 := by
          show (w.1 - v.1, w.2 - v.2) = (0, 0)
          rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]
        exact hwv (sub_eq_zero.mp hz)
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Character orthogonality detects the diagonal in the finite quadratic sum. -/
lemma quad_indicator_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A A' : ι) (W W' : κ) :
    (∑ x : ι, ∑ y : κ, (if A = x ∧ A' = x ∧ W = y ∧ W' = y then (1 : ℂ) else 0))
      = if A = A' ∧ W = W' then (1 : ℂ) else 0 := by
  by_cases h1 : A = A'
  · subst h1
    by_cases h2 : W = W'
    · subst h2
      have hinner : ∀ x : ι,
          (∑ y : κ, (if A = x ∧ A = x ∧ W = y ∧ W = y then (1 : ℂ) else 0))
            = if A = x then (1 : ℂ) else 0 := by
        intro x
        by_cases hx : A = x
        · subst hx
          simp
        · rw [Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
            ite_eq_right (fun hc : A = x ∧ A = x ∧ W = y ∧ W = y => hx hc.1)), ite_eq_right hx]
      rw [Finset.sum_congr (M := ℂ) rfl
        (fun (x : ι) (_ : x ∈ (Finset.univ : Finset ι)) => hinner x)]
      simp
    · rw [ite_eq_right (fun hc : A = A ∧ W = W' => h2 hc.2)]
      exact Finset.sum_eq_zero (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
        Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
          ite_eq_right (fun hc : A = x ∧ A = x ∧ W = y ∧ W' = y => h2 (hc.2.2.1.trans hc.2.2.2.symm))))
  · rw [ite_eq_right (fun hc : A = A' ∧ W = W' => h1 hc.1)]
    exact Finset.sum_eq_zero (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
        ite_eq_right (fun hc : A = x ∧ A' = x ∧ W = y ∧ W' = y => h1 (hc.1.trans hc.2.1.symm))))

/-- Sum if pair. -/
lemma sum_if_pair {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → ℂ) (a b : ι) :
    (∑ x : ι, (if a = x ∧ b = x then V x else 0)) = if a = b then V a else 0 := by
  by_cases h : a = b
  · subst h
    simp [and_self]
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro x _
    rw [ite_eq_right (fun hh : a = x ∧ b = x => h (hh.1.trans hh.2.symm))]

/-- Quad indicator sum dep. -/
lemma quad_indicator_sum_dep {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A A' : ι) (W1 W2 : ι → κ) :
    (∑ x : ι, ∑ y : κ, (if A = x ∧ A' = x ∧ W1 x = y ∧ W2 x = y then (1 : ℂ) else 0))
      = if A = A' ∧ W1 A = W2 A then (1 : ℂ) else 0 := by
  by_cases h1 : A = A'
  · subst h1
    have hx : ∀ x : ι,
        (∑ y : κ, (if A = x ∧ A = x ∧ W1 x = y ∧ W2 x = y then (1 : ℂ) else 0))
          = if A = x then (if W1 x = W2 x then (1 : ℂ) else 0) else 0 := by
      intro x
      by_cases hA : A = x
      · subst hA
        rw [ite_eq_left rfl]
        rw [Finset.sum_congr (M := ℂ) rfl (fun (y : κ) (_ : y ∈ (Finset.univ : Finset κ)) =>
          show ((if A = A ∧ A = A ∧ W1 A = y ∧ W2 A = y then (1 : ℂ) else 0) : ℂ)
            = (if W1 A = y ∧ W2 A = y then (1 : ℂ) else 0) by simp)]
        exact sum_if_pair (fun _ => (1 : ℂ)) (W1 A) (W2 A)
      · rw [ite_eq_right hA]
        exact Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
          ite_eq_right (fun hc : A = x ∧ A = x ∧ W1 x = y ∧ W2 x = y => hA hc.1))
    have hstep : (∑ x : ι, (if A = x then (if W1 x = W2 x then (1 : ℂ) else 0) else 0))
        = if W1 A = W2 A then (1 : ℂ) else 0 := by
      have hsingle : (∑ x : ι, (if A = x then (if W1 x = W2 x then (1 : ℂ) else 0) else 0))
          = ((if A = A then (if W1 A = W2 A then (1 : ℂ) else 0) else 0 : ℂ)) :=
        Finset.sum_eq_single A
          (fun x _ hxA => ite_eq_right (fun hc : A = x => hxA hc.symm))
          (fun hn => absurd (Finset.mem_univ A) hn)
      rw [hsingle, ite_eq_left rfl]
    by_cases h2 : W1 A = W2 A
    · rw [ite_eq_left (And.intro rfl h2), Finset.sum_congr (M := ℂ) rfl
        (fun (x : ι) (_ : x ∈ (Finset.univ : Finset ι)) => hx x), hstep, ite_eq_left h2]
    · rw [ite_eq_right (fun hc : A = A ∧ W1 A = W2 A => h2 hc.2), Finset.sum_congr (M := ℂ) rfl
        (fun (x : ι) (_ : x ∈ (Finset.univ : Finset ι)) => hx x), hstep, ite_eq_right h2]
  · rw [ite_eq_right (fun hc : A = A' ∧ W1 A = W2 A => h1 hc.1)]
    exact Finset.sum_eq_zero (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
        ite_eq_right (fun hc : A = x ∧ A' = x ∧ W1 x = y ∧ W2 x = y => h1 (hc.1.trans hc.2.1.symm))))

/-- Sqrt inverse multiplication sqrt inverse real. -/
lemma sqrt_inv_mul_sqrt_inv_real (k : ℕ) :
    (((k : ℝ).sqrt)⁻¹ : ℝ) * (((k : ℝ).sqrt)⁻¹ : ℝ) = (((k : ℕ) : ℝ)⁻¹ : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpos : (0:ℝ) < ((k:ℕ):ℝ) := Nat.cast_pos.mpr hk
    have hs : (((k:ℕ):ℝ).sqrt * ((k:ℕ):ℝ).sqrt) = ((k:ℕ):ℝ) := Real.mul_self_sqrt hpos.le
    have hne : ((k:ℕ):ℝ).sqrt ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    field_simp
    rw [pow_two, hs]

/-- Sqrt inverse multiplication sqrt inverse. -/
lemma sqrt_inv_mul_sqrt_inv' (k : ℕ) :
    ((((k : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * conj ((((k : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
      = ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
  exact sqrt_inv_mul_sqrt_inv_real k

/-- Multiplication conjugate multiplication conjugate. -/
lemma mul_conj_mul_conj {r z : ℂ} :
    (r * z) * conj (r * z) = (r * conj r) * (z * conj z) := by
  rw [conj_mulD]; ring

/-- Cast multiplication cast inverse. -/
lemma cast_mul_cast_inv (k : ℕ) (hk : k ≠ 0) :
    ((k : ℕ) : ℂ) * ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
  rw [show ((k : ℕ) : ℂ) = (((k : ℕ) : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))),
    Complex.ofReal_one]

/-- T40idx. -/
abbrev PhaseBasisIndex (q1 q2 m : ℕ) := (ZMod q1 × ZMod q2) × Fin m

/-- W of. -/
def wOf {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (b : Fin m) : ZMod q1 × ZMod q2 :=
  (x.1 * M1 b, x.2 * M2 b)

/-- W of apply. -/
lemma wOf_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (b : Fin m) :
    wOf M1 M2 x b = (x.1 * M1 b, x.2 * M2 b) := rfl

/-- Eta. -/
def eta {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) : ℕ :=
  (Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).card

/-- Eta positivity. -/
lemma eta_pos {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) {b : Fin m} (hb : wOf M1 M2 x b = w) :
    0 < eta M1 M2 x w :=
  Finset.card_pos.mpr ⟨b, by simp [hb]⟩

/-- Coset ket. -/
def cosetKet {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x d : ZMod q1 × ZMod q2) : PhaseBasisIndex q1 q2 m → ℂ :=
  fun i => if i.1 = x
    then ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 x i.2)
    else 0

/-- Coset ket apply. -/
lemma cosetKet_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x d : ZMod q1 × ZMod q2)
    (i : PhaseBasisIndex q1 q2 m) :
    cosetKet c1 c2 M1 M2 x d i
      = if i.1 = x
        then ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 x i.2)
        else 0 := rfl

/-- Ket bra coset ket apply. -/
lemma ketBra_cosetKet_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x d : ZMod q1 × ZMod q2)
    (i j : PhaseBasisIndex q1 q2 m) :
    ketBra (cosetKet c1 c2 M1 M2 x d) i j
      = if i.1 = x ∧ j.1 = x then
          ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 x i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 x j.2))
        else 0 := by
  simp only [ketBra_apply, cosetKet_apply]
  by_cases h1 : i.1 = x
  · by_cases h2 : j.1 = x
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2), conj_mulD, conj_ofReal]; ring
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc : i.1 = x ∧ j.1 = x => h2 hc.2),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun hc : i.1 = x ∧ j.1 = x => h1 hc.1), zero_mul]

/-- Coset state. -/
def cosetState {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    Matrix (PhaseBasisIndex q1 q2 m) (PhaseBasisIndex q1 q2 m) ℂ :=
  ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ x : ZMod q1 × ZMod q2, ketBra (cosetKet c1 c2 M1 M2 x d)

/-- Coset state apply. -/
lemma cosetState_apply {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2)
    (i j : PhaseBasisIndex q1 q2 m) :
    cosetState c1 c2 M1 M2 d i j
      = if i.1 = j.1 then
          ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))
        else 0 := by
  rw [cosetState, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_cosetKet_apply c1 c2 M1 M2 x d i j),
    sum_if_pair]
  by_cases h : i.1 = j.1
  · split
    · simp only [h]; ring
    · exact absurd h (by assumption)
  · simp only [ite_eq_right h, mul_zero]

/-- Coset state conjugate transpose identity. -/
lemma cosetState_conjTranspose_eq {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d)ᴴ = cosetState c1 c2 M1 M2 d := by
  rw [cosetState, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_conjTranspose_eq (cosetKet c1 c2 M1 M2 x d))]

/-- Coset state is hermitian. -/
lemma cosetState_isHermitian {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d).IsHermitian :=
  cosetState_conjTranspose_eq c1 c2 M1 M2 d

/-- Coset state positivity semidef. -/
lemma cosetState_posSemidef {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d).PosSemidef := by
  rw [cosetState]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_posSemidef (cosetKet c1 c2 M1 M2 x d)))
    (((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) (by positivity)

/-- Coset state trace. -/
lemma cosetState_trace {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d).trace = 1 := by
  have hm : (0:ℝ) < ((m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hcoef2 : ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
      = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := sqrt_inv_mul_sqrt_inv' m
  have hx : ∀ x : ZMod q1 × ZMod q2,
      (ketBra (cosetKet c1 c2 M1 M2 x d)).trace = (1 : ℂ) := by
    intro x
    show (∑ i : PhaseBasisIndex q1 q2 m, ketBra (cosetKet c1 c2 M1 M2 x d) i i) = 1
    have hbv : ∀ b : Fin m,
        ketBra (cosetKet c1 c2 M1 M2 x d) (x, b) (x, b)
          = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      intro b
      rw [ketBra_apply, cosetKet_apply, ite_eq_left rfl, mul_conj_mul_conj, hcoef2,
        pairing_mul_conj_self, mul_one]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (M := ℂ) x
      (fun x' _ hx' => ?_) (fun hn => absurd (Finset.mem_univ x) hn)]
    · rw [Finset.sum_congr (M := ℂ) rfl (fun (b : Fin m) (_ : b ∈ Finset.univ) => hbv b),
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      push_cast
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))
    ·  simp [ketBra_apply, cosetKet_apply, ite_eq_right hx']
  rw [cosetState, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hx x),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hq : ((q1 * q2 : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q1))
      (Nat.cast_ne_zero.mpr (NeZero.ne q2))
  have hqc : ((q1 : ℕ) : ℂ) * ((q2 : ℕ) : ℂ) ≠ 0 := by
    rw [← Nat.cast_mul, Nat.cast_ne_zero]
    exact mul_ne_zero (NeZero.ne q1) (NeZero.ne q2)
  push_cast
  exact inv_mul_cancel₀ hqc

/-- Avg state. -/
def avgState {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    Matrix (PhaseBasisIndex q1 q2 m) (PhaseBasisIndex q1 q2 m) ℂ :=
  ∑ d : ZMod q1 × ZMod q2, cosetState c1 c2 M1 M2 d

/-- Avg state apply. -/
lemma avgState_apply {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (i j : PhaseBasisIndex q1 q2 m) :
    avgState c1 c2 M1 M2 i j
      = if i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2
        then ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  show (∑ d : ZMod q1 × ZMod q2, cosetState c1 c2 M1 M2 d) i j = _
  rw [Matrix.sum_apply, Finset.sum_congr rfl
    (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) =>
      cosetState_apply c1 c2 M1 M2 d i j)]
  by_cases hxy : i.1 = j.1
  · simp only [ite_eq_left hxy]
    have hm : (0:ℝ) < ((m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    have hcoef : conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
        = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
      field_simp [Real.mul_self_sqrt hm.le, Real.sqrt_ne_zero'.mpr hm]
      rw [pow_two, Real.mul_self_sqrt hm.le]
    have hterm : ∀ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))
        = ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))) := by
      intro d
      rw [← hcoef]; ring
    have hstep1 : (∑ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2)))
      = (∑ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2)))) :=
      Finset.sum_congr (M := ℂ) rfl
        (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => hterm d)
    have hfact : (∑ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))))
      = ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
        (∑ d : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2)))) :=
      (Finset.mul_sum _ _ _).symm
    refine Eq.trans hstep1 ?_
    rw [hfact, sum_pairing]
    rcases eq_or_ne (wOf M1 M2 i.1 i.2) (wOf M1 M2 j.1 j.2) with hw | hw
    · rw [ite_eq_left hw, ite_eq_left (And.intro hxy hw)]
      have hq : ((q1 : ℕ) : ℂ) * ((q2 : ℕ) : ℂ) ≠ 0 := by
        rw [← Nat.cast_mul, Nat.cast_ne_zero]
        exact mul_ne_zero (NeZero.ne q1) (NeZero.ne q2)
      have hmz : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      push_cast
      rw [mul_right_comm, inv_mul_cancel₀ hq, one_mul]
    · rw [ite_eq_right hw, mul_zero,
        ite_eq_right (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hw hc.2)]
  · simp only [ite_eq_right hxy]
    rw [Finset.sum_eq_zero (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => rfl),
      ite_eq_right (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hxy hc.1)]

/-- Swket. -/
def SWket {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) : PhaseBasisIndex q1 q2 m → ℂ :=
  fun i => if i.1 = x ∧ i.2 ∈ Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)
    then ((((((eta M1 M2 x w : ℕ) : ℝ).sqrt)⁻¹ : ℝ) : ℂ))
    else 0

/-- Ket bra swket apply. -/
lemma ketBra_SWket_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) (i j : PhaseBasisIndex q1 q2 m) :
    ketBra (SWket M1 M2 x w) i j
      = if i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧ wOf M1 M2 x j.2 = w
        then ((((eta M1 M2 x w : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [ketBra_apply, SWket, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i.1 = x ∧ wOf M1 M2 x i.2 = w
  · by_cases h2 : j.1 = x ∧ wOf M1 M2 x j.2 = w
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩,
        sqrt_inv_mul_sqrt_inv' (eta M1 M2 x w)]
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
          wOf M1 M2 x j.2 = w => h2 ⟨hc.2.1, hc.2.2.2⟩),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [ite_eq_right h1,
      ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
        wOf M1 M2 x j.2 = w => h1 ⟨hc.1, hc.2.2.1⟩), zero_mul]

/-- Avg state identity diag. -/
lemma avgState_eq_diag {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    avgState c1 c2 M1 M2
      = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ x : ZMod q1 × ZMod q2, ∑ w : ZMod q1 × ZMod q2,
          ((((eta M1 M2 x w : ℕ) : ℂ)) • ketBra (SWket M1 M2 x w)) := by
  funext i j
  have hentry : ∀ x w : ZMod q1 × ZMod q2,
      ((((eta M1 M2 x w : ℕ) : ℂ)) • ketBra (SWket M1 M2 x w)) i j
        = if i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧ wOf M1 M2 x j.2 = w
          then (1 : ℂ) else 0 := by
    intro x w
    rw [Matrix.smul_apply, smul_eq_mul, ketBra_SWket_apply]
    by_cases h1 : i.1 = x ∧ wOf M1 M2 x i.2 = w
    · by_cases h2 : j.1 = x ∧ wOf M1 M2 x j.2 = w
      · have hwpos : 0 < eta M1 M2 x w := eta_pos M1 M2 x w h1.2
        rw [ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩, ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩]
        exact cast_mul_cast_inv (eta M1 M2 x w) (Nat.ne_of_gt hwpos)
      · rw [ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
          wOf M1 M2 x j.2 = w => h2 ⟨hc.2.1, hc.2.2.2⟩),
          ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
          wOf M1 M2 x j.2 = w => h2 ⟨hc.2.1, hc.2.2.2⟩), mul_zero]
    · rw [ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
        wOf M1 M2 x j.2 = w => h1 ⟨hc.1, hc.2.2.1⟩),
        ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
        wOf M1 M2 x j.2 = w => h1 ⟨hc.1, hc.2.2.1⟩), mul_zero]
  rw [avgState_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, hentry]
  by_cases hij : i.1 = j.1
  · rcases eq_or_ne (wOf M1 M2 i.1 i.2) (wOf M1 M2 j.1 j.2) with hw | hw
    · have hC : i.1 = i.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 i.1 j.2 :=
        ⟨rfl, hw.trans (congrArg (fun x => wOf M1 M2 x j.2) hij).symm⟩
      rw [quad_indicator_sum_dep i.1 j.1 (fun x => wOf M1 M2 x i.2) (fun x => wOf M1 M2 x j.2),
        ← hij, ite_eq_left hC, ite_eq_left hC, mul_one]
    · rw [quad_indicator_sum_dep i.1 j.1 (fun x => wOf M1 M2 x i.2) (fun x => wOf M1 M2 x j.2),
        ite_eq_right (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hw hc.2),
        ite_eq_right (by
          intro hc
          exact hw (hc.2.trans (congrArg (fun x => wOf M1 M2 x j.2) hij))),
        mul_zero]
  · rw [quad_indicator_sum_dep i.1 j.1 (fun x => wOf M1 M2 x i.2) (fun x => wOf M1 M2 x j.2),
      ite_eq_right (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hij hc.1),
      ite_eq_right (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 i.1 j.2 => hij hc.1),
      mul_zero]

/-- Sqrt eta. -/
def sqrtEta {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) : ℝ := Real.sqrt ((eta M1 M2 x w : ℕ) : ℝ)

/-- Sqrt sum. -/
def sqrtSum {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) : ℝ := ∑ w : ZMod q1 × ZMod q2, sqrtEta M1 M2 x w

/-- Psucc formula. -/
def psuccFormula {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) : ℝ :=
  ((((q1 * q2) ^ 2 * m : ℕ) : ℝ)⁻¹) *
    ∑ x : ZMod q1 × ZMod q2, (sqrtSum M1 M2 x) ^ 2

/-- Per hyp phase. -/
def perHypPhase {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) : ℝ :=
  ((((q1 * q2) ^ 2 * m : ℕ) : ℝ)⁻¹) *
    ∑ x : ZMod q1 × ZMod q2, ∑ w : ZMod q1 × ZMod q2, ∑ v : ZMod q1 × ZMod q2,
      (pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v))).re *
        Real.sqrt (((eta M1 M2 x w : ℕ) * (eta M1 M2 x v : ℕ) : ℕ) : ℝ)

/-- The one-copy phase success reduces to a normalized square-root fiber sum. -/
theorem phase_success_eq {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d : ZMod q1 × ZMod q2) :
    perHypPhase c1 c2 M1 M2 d = psuccFormula M1 M2 := by
  have hx : ∀ x : ZMod q1 × ZMod q2,
      (∑ w : ZMod q1 × ZMod q2, ∑ v : ZMod q1 × ZMod q2,
        (pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v))).re *
          Real.sqrt (((eta M1 M2 x w : ℕ) * (eta M1 M2 x v : ℕ) : ℕ) : ℝ))
      = (sqrtSum M1 M2 x) ^ 2 := by
    intro x
    have h2 : ∀ w : ZMod q1 × ZMod q2,
        (∑ v : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v))).re *
            Real.sqrt (((eta M1 M2 x w : ℕ) * (eta M1 M2 x v : ℕ) : ℕ) : ℝ))
        = Real.sqrt ((eta M1 M2 x w : ℕ) : ℝ) * (sqrtSum M1 M2 x) := by
      intro w
      rw [sqrtSum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl
        (fun (v : ZMod q1 × ZMod q2) (_ : v ∈ Finset.univ) => ?_)
      rw [show pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v)) = (1 : ℂ)
          from pairing_mul_conj_self c1 c2 d (w - v), Complex.one_re, one_mul,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      simp only [sqrtEta]
    rw [Finset.sum_congr (M := ℝ) rfl (fun w (_ : w ∈ Finset.univ) => h2 w),
      ← Finset.sum_mul, sqrtSum, pow_two]
    exact mul_comm (∑ w : ZMod q1 × ZMod q2, sqrtEta M1 M2 x w) (sqrtSum M1 M2 x)
  rw [perHypPhase, psuccFormula]
  congr 1
  refine Finset.sum_congr (M := ℝ) rfl
    (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hx x)

/-- The one-copy phase expression has the same value at every hidden label. -/
def LabelIndependentPhaseSuccess {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) : Prop :=
  ∀ d : ZMod q1 × ZMod q2, perHypPhase c1 c2 M1 M2 d = psuccFormula M1 M2

/-- Phase success identity for all labels. -/
theorem phase_success_eq_for_all_labels {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    LabelIndependentPhaseSuccess c1 c2 M1 M2 := fun d => phase_success_eq c1 c2 M1 M2 d

/-- Per hyp phase d independent. -/
theorem perHypPhase_d_independent {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d d' : ZMod q1 × ZMod q2) :
    perHypPhase c1 c2 M1 M2 d = perHypPhase c1 c2 M1 M2 d' := by
  rw [phase_success_eq c1 c2 M1 M2 d, phase_success_eq c1 c2 M1 M2 d']

/-- Prop41 bound. -/
def Prop41_bound (q1 q2 : ℕ) (p : ℕ) : ℝ :=
  ((Nat.totient q1 * Nat.totient q2 * p : ℕ) : ℝ) / (((q1 * q2) ^ 2 : ℕ) : ℝ)

/-- Prop41 statement. -/
def Prop41_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (p : ℕ) : Prop :=
  psuccFormula M1 M2 ≥ Prop41_bound q1 q2 p

/-- Eta upper bound one of injective. -/
lemma eta_le_one_of_injective {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (hinj : Function.Injective (wOf M1 M2 x))
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ 1 := by
  refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hinj (ha.trans hb.symm)

/-- Sqrt eta identity cast. -/
lemma sqrtEta_eq_cast {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) (h : eta M1 M2 x w ≤ 1) :
    sqrtEta M1 M2 x w = ((eta M1 M2 x w : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (eta M1 M2 x w) with h0 | h0
  · rw [sqrtEta, h0, Nat.cast_zero, Real.sqrt_zero]
  · have h1 : eta M1 M2 x w = 1 := Nat.le_antisymm h (Nat.succ_le_of_lt h0)
    rw [sqrtEta, h1, Nat.cast_one, Real.sqrt_one]

/-- Sum eta identity cardinality. -/
lemma sum_eta_eq_card {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m] (M1 : Fin m → ZMod q1)
    (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2) :
    (∑ w : ZMod q1 × ZMod q2, eta M1 M2 x w) = m := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (ZMod q1 × ZMod q2))) (g := wOf M1 M2 x)
  simp at h
  simpa [eta] using h

/-- Sqrt sum square identity of injective. -/
lemma sqrtSum_sq_eq_of_injective {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m] (M1 : Fin m → ZMod q1)
    (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2)
    (hinj : Function.Injective (wOf M1 M2 x)) :
    (sqrtSum M1 M2 x) ^ 2 = ((m * m : ℕ) : ℝ) := by
  rw [sqrtSum, Finset.sum_congr rfl (fun w (_ : w ∈ Finset.univ) =>
    sqrtEta_eq_cast M1 M2 x w (eta_le_one_of_injective M1 M2 x hinj w)),
    ← Nat.cast_sum, sum_eta_eq_card, Nat.cast_mul, pow_two]

/-- Psucc formula identity of injective. -/
lemma psuccFormula_eq_of_injective {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hinj : ∀ x : ZMod q1 × ZMod q2, Function.Injective (wOf M1 M2 x)) :
    psuccFormula M1 M2 = ((m : ℕ) : ℝ) / (((q1 * q2 : ℕ) : ℝ)) := by
  rw [psuccFormula, Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
    sqrtSum_sq_eq_of_injective M1 M2 x (hinj x)), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_mul]
  have h1 : ((q1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q1)
  have h2 : ((q2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q2)
  have hm : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp
  push_cast
  ring

end Qatlib.Concepts.SemidirectHSP.BicharacterPairing
