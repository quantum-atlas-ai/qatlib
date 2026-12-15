/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.FiberCounting.FiberSuccess

/-!
# Injectivity of finite geometric blocks

Bounds fiber sizes using injectivity on each block and gives sufficient
conditions on the prime and action multiplier.
-/

@[expose] public section

set_option autoImplicit false

open Finset Qatlib.Concepts.SemidirectHSP.BicharacterPairing Qatlib.Concepts.SemidirectHSP.FiberSuccess

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.InjectiveBlockSums

/-- Geo sum. -/
def geoSum {q : ℕ} (ν : ZMod q) : ℕ → ZMod q
  | 0 => 0
  | s + 1 => geoSum ν s + ν ^ s

/-- Geo sum zero. -/
lemma geoSum_zero {q : ℕ} (ν : ZMod q) : geoSum ν 0 = 0 := rfl

/-- Geo sum the successor index. -/
lemma geoSum_succ {q : ℕ} (ν : ZMod q) (s : ℕ) :
    geoSum ν (s + 1) = geoSum ν s + ν ^ s := rfl

/-- Geo sum addition. -/
lemma geoSum_add {q : ℕ} (ν : ZMod q) (a : ℕ) : ∀ b : ℕ,
    geoSum ν (a + b) = geoSum ν a + ν ^ a * geoSum ν b := by
  intro b
  induction b with
  | zero => rw [geoSum_zero, mul_zero, Nat.add_zero, add_zero]
  | succ b ih =>
    have h1 : geoSum ν (a + (b + 1)) = geoSum ν (a + b) + ν ^ (a + b) := geoSum_succ ν _
    rw [h1, ih, geoSum_succ]
    ring

/-- Geo sum multiplication subtraction one. -/
lemma geoSum_mul_sub_one {q : ℕ} (ν : ZMod q) : ∀ s : ℕ,
    (ν - 1) * geoSum ν s = ν ^ s - 1 := by
  intro s
  induction s with
  | zero => rw [geoSum_zero, mul_zero, pow_zero, sub_self]
  | succ s ih => rw [geoSum_succ, mul_add, ih]; ring

/-- Pow identity one of geo sum identity zero. -/
lemma pow_eq_one_of_geoSum_eq_zero {q : ℕ} {ν : ZMod q} {s : ℕ} (h : geoSum ν s = 0) :
    ν ^ s = 1 := by
  have h1 := geoSum_mul_sub_one ν s
  rw [h, mul_zero] at h1
  exact sub_eq_zero.mp h1.symm

/-- Prime divisibility of pow identity one. -/
lemma prime_dvd_of_pow_eq_one {q : ℕ} {ν : ZMod q} (hne : ν ≠ 1) {p : ℕ}
    (hp : Nat.Prime p) {a s : ℕ} (hpa : ν ^ (p ^ a) = 1) (hs : ν ^ s = 1) :
    p ∣ s := by
  have h1 : orderOf ν ∣ p ^ a := orderOf_dvd_iff_pow_eq_one.mpr hpa
  obtain ⟨b, _hble, hbeq⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hne1 : orderOf ν ≠ 1 := by
    intro hc
    exact hne (orderOf_eq_one_iff.mp hc)
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, Nat.pow_zero] at hbeq
    exact hne1 hbeq
  have hdvd : p ∣ orderOf ν := by
    rw [hbeq]
    exact dvd_pow_self p hb0
  exact Nat.dvd_trans hdvd (orderOf_dvd_iff_pow_eq_one.mpr hs)

/-- Geo sum block injectivity. -/
lemma geoSum_block_inj {q : ℕ} {ν : ZMod q} (hunit : IsUnit ν) (hne : ν ≠ 1)
    {p : ℕ} (hp : Nat.Prime p) (hpow : ∃ a : ℕ, ν ^ (p ^ a) = 1)
    (j : ℕ) {r r' : ℕ} (hr'r : r' < r) (hr : r < p) :
    geoSum ν (p * j + r) ≠ geoSum ν (p * j + r') := by
  obtain ⟨a, hpa⟩ := hpow
  intro heq
  have hshift : geoSum ν ((p * j + r') + (r - r'))
      = geoSum ν (p * j + r') + ν ^ (p * j + r') * geoSum ν (r - r') :=
    geoSum_add ν (p * j + r') (r - r')
  have hsame : p * j + r' + (r - r') = p * j + r := by omega
  rw [hsame] at hshift
  rw [hshift] at heq
  have h2 : geoSum ν (p * j + r') + ν ^ (p * j + r') * geoSum ν (r - r')
      = geoSum ν (p * j + r') + 0 := by rw [add_zero]; exact heq
  have hC : ν ^ (p * j + r') * geoSum ν (r - r') = 0 :=
    add_left_cancel h2
  have h0 : geoSum ν (r - r') = 0 :=
    IsUnit.mul_right_cancel (a := geoSum ν (r - r')) (b := ν ^ (p * j + r'))
      (c := 0) (IsUnit.pow _ hunit)
      (by rw [mul_comm, zero_mul]; exact hC)
  have hp1 := pow_eq_one_of_geoSum_eq_zero h0
  have hdvd := prime_dvd_of_pow_eq_one hne hp hpa hp1
  have hpos : 0 < r - r' := by omega
  have hle : p ≤ r - r' := Nat.le_of_dvd hpos hdvd
  omega

/-- Geo sum fin block injectivity aux. -/
private lemma geoSum_fin_block_inj_aux {q m : ℕ} [NeZero q] {p : ℕ} (hp : Nat.Prime p)
    {ν : ZMod q} (hunit : IsUnit ν) (hne : ν ≠ 1) (hpow : ∃ a : ℕ, ν ^ (p ^ a) = 1)
    {b b' : Fin m} (hlt : b'.val < b.val) (hblk : b.val / p = b'.val / p) :
    geoSum ν b.val ≠ geoSum ν b'.val := by
  obtain ⟨a, hpa⟩ := hpow
  set j := b.val / p with hj
  have hb : b.val = p * j + b.val % p := by
    rw [hj]; exact (Nat.div_add_mod b.val p).symm
  have hb' : b'.val = p * j + b'.val % p := by
    have h0 := Nat.div_add_mod b'.val p
    rw [← hblk] at h0
    exact h0.symm
  have hr : b.val % p < p := Nat.mod_lt b.val hp.pos
  have hr' : b'.val % p < p := Nat.mod_lt b'.val hp.pos
  have hlt2 : b'.val % p < b.val % p := by omega
  have key := geoSum_block_inj hunit hne hp ⟨a, hpa⟩ j
    (r := b.val % p) (r' := b'.val % p) hlt2 hr
  rw [← hb, ← hb'] at key
  exact key

/-- Geo sum fin block injectivity. -/
lemma geoSum_fin_block_inj {q m : ℕ} [NeZero q] {p : ℕ} (hp : Nat.Prime p)
    {ν : ZMod q} (hunit : IsUnit ν) (hne : ν ≠ 1) (hpow : ∃ a : ℕ, ν ^ (p ^ a) = 1)
    {b b' : Fin m} (hneb : b ≠ b') (hblk : b.val / p = b'.val / p) :
    geoSum ν b.val ≠ geoSum ν b'.val := by
  rcases lt_or_gt_of_ne (fun hc => hneb (Fin.val_inj.mp hc)) with h | h
  · exact Ne.symm (geoSum_fin_block_inj_aux hp hunit hne hpow h hblk.symm)
  · exact geoSum_fin_block_inj_aux hp hunit hne hpow h hblk

/-- Eta upper bound of comp1 block injectivity. -/
lemma eta_le_of_comp1_blockInj {q1 q2 m L p : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2)
    (hLp : L * p = m)
    (hcancel : ∀ u v : ZMod q1, x.1 * u = x.1 * v → u = v)
    (hinj : ∀ b b' : Fin m, b ≠ b' → b.val / p = b'.val / p → M1 b ≠ M1 b')
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ L := by
  have hblock : ∀ b : Fin m, b.val / p < L := fun b =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p L, hLp]; exact b.isLt)
  have hinjOn : Set.InjOn
      (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))
      ↑(Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)) := by
    intro b hb b' hb' hgb
    have hval : b.val / p = b'.val / p := congrArg Fin.val hgb
    by_cases hbne : b = b'
    · exact hbne
    · exfalso
      have hmem1 : wOf M1 M2 x b = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb)).2
      have hmem2 : wOf M1 M2 x b' = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb')).2
      have h1 : M1 b = M1 b' :=
        hcancel _ _ (congrArg Prod.fst (hmem1.trans hmem2.symm))
      exact absurd h1 (hinj b b' hbne hval)
  have hcard := Finset.card_image_of_injOn hinjOn
  calc eta M1 M2 x w
      = (Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).card := rfl
    _ = ((Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).image
          (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = L := by simp

/-- Eta upper bound of comp2 block injectivity. -/
lemma eta_le_of_comp2_blockInj {q1 q2 m L p : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2)
    (hLp : L * p = m)
    (hcancel : ∀ u v : ZMod q2, x.2 * u = x.2 * v → u = v)
    (hinj : ∀ b b' : Fin m, b ≠ b' → b.val / p = b'.val / p → M2 b ≠ M2 b')
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ L := by
  have hblock : ∀ b : Fin m, b.val / p < L := fun b =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p L, hLp]; exact b.isLt)
  have hinjOn : Set.InjOn
      (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))
      ↑(Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)) := by
    intro b hb b' hb' hgb
    have hval : b.val / p = b'.val / p := congrArg Fin.val hgb
    by_cases hbne : b = b'
    · exact hbne
    · exfalso
      have hmem1 : wOf M1 M2 x b = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb)).2
      have hmem2 : wOf M1 M2 x b' = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb')).2
      have h1 : M2 b = M2 b' :=
        hcancel _ _ (congrArg Prod.snd (hmem1.trans hmem2.symm))
      exact absurd h1 (hinj b b' hbne hval)
  have hcard := Finset.card_image_of_injOn hinjOn
  calc eta M1 M2 x w
      = (Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).card := rfl
    _ = ((Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).image
          (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = L := by simp

/-- Fiber bound of nontrivial component. -/
lemma fiberBound_of_nontrivial_component {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (hx1 : IsUnit x.1) (hx2 : IsUnit x.2)
    (_hp : Nat.Prime p) (hLp : L * p = m)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hM1 : ∀ b : Fin m, M1 b = geoSum ν1 b.val)
    (hM2 : ∀ b : Fin m, M2 b = geoSum ν2 b.val)
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ∃ a : ℕ, ν1 ^ (p ^ a) = 1) (hν2pow : ∃ a : ℕ, ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1)
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ L := by
  rcases hne with hne1 | hne2
  · refine eta_le_of_comp1_blockInj M1 M2 x hLp
      (fun u v hc => IsUnit.mul_right_injective hx1 hc) ?_ w
    intro b b' hbne hblk
    by_contra hc
    rw [hM1, hM1] at hc
    exact absurd hc (geoSum_fin_block_inj _hp hν1 hne1 hν1pow hbne hblk)
  · refine eta_le_of_comp2_blockInj M1 M2 x hLp
      (fun u v hc => IsUnit.mul_right_injective hx2 hc) ?_ w
    intro b b' hbne hblk
    by_contra hc
    rw [hM2, hM2] at hc
    exact absurd hc (geoSum_fin_block_inj _hp hν2 hne2 hν2pow hbne hblk)

/-- Bound success when a nontrivial component gives injective blocks. -/
theorem success_lower_bound_of_nontrivial_component {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : Nat.Prime p) (hLp : L * p = m)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hM1 : ∀ b : Fin m, M1 b = geoSum ν1 b.val)
    (hM2 : ∀ b : Fin m, M2 b = geoSum ν2 b.val)
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ∃ a : ℕ, ν1 ^ (p ^ a) = 1) (hν2pow : ∃ a : ℕ, ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1) :
    Prop41_statement M1 M2 p := by
  have hfib : Qatlib.Concepts.SemidirectHSP.FiberSuccess.FiberBound q1 q2 m L M1 M2 := by
    intro x hxw w
    obtain ⟨hc1, hc2⟩ := (Finset.mem_filter.mp hxw).2
    have hx1 : IsUnit x.1 := by
      have h := (ZMod.isUnit_iff_coprime x.1.val q1).mpr (Nat.Coprime.symm hc1)
      simpa using h
    have hx2 : IsUnit x.2 := by
      have h := (ZMod.isUnit_iff_coprime x.2.val q2).mpr (Nat.Coprime.symm hc2)
      simpa using h
    exact fiberBound_of_nontrivial_component M1 M2 x hx1 hx2 hp hLp hM1 hM2 hν1 hν2
      hν1pow hν2pow hne w
  exact psuccFormula_ge_of_fiberBound M1 M2 hp.pos hLp hfib

/-- Specialize the success bound to geometric sums of powers. -/
theorem success_lower_bound_for_power_components {q1 q2 m p a : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : Nat.Prime p) (ha : 1 ≤ a) (hm : m = p ^ a)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hM1 : ∀ b : Fin m, M1 b = geoSum ν1 b.val)
    (hM2 : ∀ b : Fin m, M2 b = geoSum ν2 b.val)
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ν1 ^ (p ^ a) = 1) (hν2pow : ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1) :
    Prop41_statement M1 M2 p := by
  refine success_lower_bound_of_nontrivial_component M1 M2 hp (L := p ^ (a - 1)) ?_ hM1 hM2
    hν1 hν2 ⟨a, hν1pow⟩ ⟨a, hν2pow⟩ hne
  have hkey : p ^ (a - 1) * p = p ^ a := by
    rw [← Nat.pow_succ p (a - 1)]
    congr 1
    omega
  rw [hm]
  exact hkey

/-- Block seq. -/
def blockSeq {q : ℕ} (ν : ZMod q) (m : ℕ) : Fin m → ZMod q :=
  fun b => geoSum ν b.val

/-- Combine either component's block injectivity with the fiber estimate. -/
theorem success_lower_bound_of_block_injections {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (hp : Nat.Prime p) (hLp : L * p = m)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ∃ a : ℕ, ν1 ^ (p ^ a) = 1) (hν2pow : ∃ a : ℕ, ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1) :
    Prop41_statement (blockSeq ν1 m) (blockSeq ν2 m) p :=
  success_lower_bound_of_nontrivial_component _ _ hp hLp
    (fun _ => rfl) (fun _ => rfl) hν1 hν2 hν1pow hν2pow hne

end Qatlib.Concepts.SemidirectHSP.InjectiveBlockSums
