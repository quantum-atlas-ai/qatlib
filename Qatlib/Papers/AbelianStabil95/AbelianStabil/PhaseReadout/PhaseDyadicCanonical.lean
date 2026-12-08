/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationMeasuredBits
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseDyadicCarryWord

@[expose] public section

/-!
# Canonical dyadic assembly by appending one numerator bit

[Kitaev1995], Lemma 10. A normalized dyadic lift keeps the existing low
numerator wires. The next high bit depends on the octant label, the
previous numerator's two high bits, and a lower-nonzero flag.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Dividing a scaled difference by four times its scale depends only on
the quotient of the old numerator and whether its remainder is zero. -/
private theorem phase_dyadic_lift_quotient (H a y : ℤ) (hH : 0 < H) :
    (a*H-y)/(4*H) = (a-y/H-(if y%H = 0 then 0 else 1))/4 := by
  let e : ℤ := if y%H = 0 then 0 else 1
  let d := a-y/H-e
  let r := e*H-y%H
  have hy := Int.emod_add_mul_ediv y H
  have hmod0 := Int.emod_nonneg y hH.ne'
  have hmod := Int.emod_lt_of_pos y hH
  have hr : 0 ≤ r ∧ r < H := by
    by_cases hz : y%H=0
    · simp [r, e, hz, hH]
    · dsimp only [r, e]
      rw [ite_eq_right hz, one_mul]
      omega
  have hd := Int.emod_add_mul_ediv d 4
  have hN : a*H-y = (d/4)*(4*H)+(d%4)*H+r := by
    calc
      a*H-y = d*H+r := by
        dsimp only [d, r]
        linear_combination hy
      _ = _ := by linear_combination -H*hd
  have hd0 : 0 ≤ d%4 := Int.emod_nonneg _ (by decide)
  have hd4 : d%4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hv0 := mul_nonneg hd0 hH.le
  have hv4 : (d%4)*H ≤ 3*H := mul_le_mul_of_nonneg_right (by omega) hH.le
  change (a*H-y)/(4*H) = d/4
  apply (Int.ediv_eq_iff_of_pos (by positivity)).mpr
  rw [hN]
  omega

/-- Normalizing before or after a dyadic lift yields the same low wires.
The parity of the normalized lift supplies the newly appended high bit. -/
private theorem phase_dyadic_normalize_lift (M a b : ℤ) (hM : 0 < M) :
    (a+M*((b-a)/M))%(2*M) = a%M+M*(((b-a%M)/M)%2) := by
  let x := a%M
  let q := (b-x)/M
  have ha := Int.emod_add_mul_ediv a M
  have hq : (b-a)/M = q-a/M := by
    rw [show b-a = (b-x)-(a/M)*M by dsimp [x]; linear_combination ha,
      Int.sub_mul_ediv_right _ _ hM.ne']
  have hsum : a+M*((b-a)/M) = x+M*q := by
    rw [hq]
    dsimp only [x]
    linear_combination -ha
  have hqd := Int.emod_add_mul_ediv q 2
  have hsum' : x+M*q = (x+M*(q%2))+(2*M)*(q/2) := by
    linear_combination -M*hqd
  have hx : 0 ≤ x ∧ x < M := ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  have hb : 0 ≤ q%2 ∧ q%2 < 2 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hb0 : 0 ≤ M*(q%2) := mul_nonneg hM.le hb.1
  have hb1 : M*(q%2) ≤ M := by
    calc
      _ ≤ M*1 := mul_le_mul_of_nonneg_left (by omega) hM.le
      _ = M := mul_one _
  change (a+M*((b-a)/M))%(2*M) = x+M*(q%2)
  rw [hsum, hsum', Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Appends the new high bit to a normalized old numerator. The old
word has `n+3` positions, so its new high position is `4 * (2 * 2^n)`. -/
def phaseCanonicalDyadicLift (n : ℕ) (s : Fin 8) (y : ℤ) : ℤ :=
  let H := 2*(2 : ℤ)^n
  let lead := y/H
  let nz : ℤ := if y%H=0 then 0 else 1
  y+(4*H)*((((s.val : ℤ)+2-lead-nz)/4)%2)

/-- Normalized dyadic assembly from highest to lowest scale, appending
one numerator bit at every lift. -/
def dyadicCanonicalNumerator : (n : ℕ) → (Fin (n+1) → Fin 8) → ℤ
  | 0, s => (s 0).val
  | n+1, s => phaseCanonicalDyadicLift n (s 0) (dyadicCanonicalNumerator n (fun j => s j.succ))

/-- Dyadic assembly by appending bits gives the residue of the actual
integer dyadic decoder on its source grid. -/
theorem dyadic_canonical_numerator_eq (n : ℕ) (s : Fin (n+1) → Fin 8) :
    dyadicCanonicalNumerator n s = dyadicOctantNumerator n s % (8*(2 : ℤ)^n) := by
  induction n with
  | zero =>
    have hh : ((s 0).val : ℤ) < 8 := by exact_mod_cast (s 0).isLt
    simpa only [dyadicCanonicalNumerator, dyadicOctantNumerator, pow_zero, mul_one] using
      (Int.emod_eq_of_lt (show (0 : ℤ) ≤ (s 0).val by positivity) hh).symm
  | succ n ih =>
    let H := 2*(2 : ℤ)^n
    let M := 8*(2 : ℤ)^n
    let a := dyadicOctantNumerator n (fun j => s j.succ)
    let z := ((s 0).val : ℤ)+2
    have hH : 0 < H := by dsimp [H]; positivity
    have hM : 0 < M := by dsimp [M]; positivity
    have hm : M = 4*H := by dsimp [M, H]; ring
    have hgrid : 8*(2 : ℤ)^(n+1) = 2*M := by rw [pow_succ]; dsimp [M]; ring
    rw [dyadicCanonicalNumerator, ih, hgrid]
    change phaseCanonicalDyadicLift n (s 0) (a%M) = (a+M*((z*H-a)/M))%(2*M)
    rw [phase_dyadic_normalize_lift M a (z*H) hM]
    have hq : (z*H-a%M)/M = (z-(a%M)/H-(if (a%M)%H=0 then 0 else 1))/4 := by
      calc
        _ = (z*H-a%M)/(4*H) := by rw [← hm]
        _ = _ := phase_dyadic_lift_quotient H z (a%M) hH
    rw [hq]
    change a%M+(4*H)*(((z-(a%M)/H-(if (a%M)%H=0 then 0 else 1))/4)%2) = _
    rw [← hm]

/-- Every normalized word is in the canonical nonnegative grid range. -/
theorem dyadic_canonical_numerator_range (n : ℕ) (s : Fin (n+1) → Fin 8) :
    0 ≤ dyadicCanonicalNumerator n s ∧ dyadicCanonicalNumerator n s < 8*(2 : ℤ)^n := by
  have hp : 0 < 8*(2 : ℤ)^n := by positivity
  rw [dyadic_canonical_numerator_eq]
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

/-- The clean carry word's logical bit is the bit appended by the source
normalized lift, when its six input wires give the octant, the leading
pair and the lower-nonzero flag. -/
theorem phase_canonical_dyadic_lift_high_bit (n : ℕ) (s : Fin 8) (y : ℤ)
    (s₀ s₁ s₂ t₀ t₁ nz : Bool)
    (hs : (s.val : ℤ) = (s₀.toNat : ℤ)+2*(s₁.toNat : ℤ)+4*(s₂.toNat : ℤ))
    (ht : y/(2*(2 : ℤ)^n) = (t₀.toNat : ℤ)+2*(t₁.toNat : ℤ))
    (hnz : (if y%(2*(2 : ℤ)^n)=0 then 0 else 1 : ℤ) = (nz.toNat : ℤ)) :
    phaseCanonicalDyadicLift n s y =
      y+(4*(2*(2 : ℤ)^n))*((phaseDyadicHighBit s₀ s₁ s₂ t₀ t₁ nz).toNat : ℤ) := by
  let d := ((s₀.toNat : ℤ)+2*(s₁.toNat : ℤ)+4*(s₂.toNat : ℤ)+2-
    ((t₀.toNat : ℤ)+2*(t₁.toNat : ℤ))-(nz.toNat : ℤ))/4
  have hval := phase_dyadic_high_bit_value s₀ s₁ s₂ t₀ t₁ nz
  change (phaseDyadicHighBit s₀ s₁ s₂ t₀ t₁ nz).toNat = (d%2).toNat at hval
  have he : ((phaseDyadicHighBit s₀ s₁ s₂ t₀ t₁ nz).toNat : ℤ) = d%2 := by
    rw [hval, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  dsimp only [phaseCanonicalDyadicLift]
  rw [hs, ht, hnz, he]

/-- Advancing the leading pair after appending a bit shifts the old top
wire into the lower leading position. The next lower-nonzero flag is the
OR of the former flag and the former lower leading wire. -/
theorem phase_dyadic_append_summary (H y : ℤ) (hH : 0 < H) (t₀ t₁ b : Bool)
    (ht : y/H = (t₀.toNat : ℤ)+2*(t₁.toNat : ℤ)) :
    let u := y+(4*H)*(b.toNat : ℤ)
    let nz := decide (y%H ≠ 0)
    u/(2*H) = (t₁.toNat : ℤ)+2*(b.toNat : ℤ) ∧
      decide (u%(2*H) ≠ 0) = (t₀ || nz) := by
  let u := y+(4*H)*(b.toNat : ℤ)
  let r := (t₀.toNat : ℤ)*H+y%H
  let q := (t₁.toNat : ℤ)+2*(b.toNat : ℤ)
  have hrY := Int.emod_nonneg y hH.ne'
  have hrY' := Int.emod_lt_of_pos y hH
  have hr : 0 ≤ r ∧ r < 2*H := by
    have h₀ : 0 ≤ (t₀.toNat : ℤ) := by positivity
    have h₁ : (t₀.toNat : ℤ) ≤ 1 := by cases t₀ <;> decide
    have h₂ := mul_nonneg h₀ hH.le
    have h₃ := mul_le_mul_of_nonneg_right h₁ hH.le
    dsimp only [r]
    rw [one_mul] at h₃
    omega
  have he : u = r+(2*H)*q := by
    have h := Int.emod_add_mul_ediv y H
    rw [ht] at h
    dsimp only [u, r, q]
    linear_combination -h
  have hp : 0 < 2*H := by omega
  have hq : u/(2*H) = q := by
    apply (Int.ediv_eq_iff_of_pos hp).mpr
    rw [he, mul_comm q]
    omega
  have hrem : u%(2*H) = r := by
    rw [he, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hr.1 hr.2
  refine ⟨hq, ?_⟩
  change decide (u%(2*H) ≠ 0) = (t₀ || decide (y%H ≠ 0))
  rw [hrem]
  cases t₀
  · simp [r]
  · have hne : r ≠ 0 := by dsimp [r]; omega
    simp [hne]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
