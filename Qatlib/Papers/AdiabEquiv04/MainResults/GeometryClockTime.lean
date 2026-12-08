/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

@[expose] public section

/-!
# Time coordinates for the geometrical clock

In [AharonovEtAl2007Adiabatic], §§4.1 and 4.3, the (R) rounds use
(2n) steps each. The quotient gives the round column and the remainder
gives the down-stage or up-stage position.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The arranged circuit has n downward and n upward steps per round. -/
def clockLength (n R : ℕ) : ℕ := 2 * n * R

/-- The actual shape at one bounded source time. -/
def clockShape {n R : ℕ} (t : Fin (clockLength n R + 1)) : Shape n R :=
  let r := t.val / (2 * n)
  let k := t.val % (2 * n)
  if k ≤ n then downShape r k else upShape r (k - n)

/-- A round and its within-round phase locate a nonterminal time. -/
def roundTime {n R : ℕ} (r : Fin R) (k : Fin (2 * n)) : Fin (clockLength n R + 1) :=
  ⟨2 * n * r.val + k.val, by
    have h := Nat.mul_le_mul_left (2 * n) (show r.val + 1 ≤ R from r.isLt)
    rw [Nat.mul_succ] at h
    unfold clockLength
    have hk := k.isLt
    omega⟩

/-- At a round time the source uses the corresponding down or up stage. -/
theorem clock_shape_round {n R : ℕ} (hn : 0 < n) (r : Fin R) (k : Fin (2 * n)) :
    clockShape (roundTime r k) =
      if k.val ≤ n then downShape r.val k.val else upShape r.val (k.val - n) := by
  have hp : 0 < 2 * n := by omega
  simp only [clockShape, roundTime, Nat.mul_add_div hp, Nat.div_eq_of_lt k.isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

/-- At the final clock time, the active particles are all first-phase in the output column. -/
theorem clock_shape_terminal {n R : ℕ} (hn : 0 < n) :
    clockShape (n := n) (R := R) (Fin.last (clockLength n R)) = downShape R 0 := by
  have hp : 0 < 2 * n := by omega
  simp only [clockShape, Fin.val_last, clockLength, Nat.mul_div_cancel_left _ hp,
    Nat.mul_mod_right, Nat.zero_le, ite_true]

/-- Every bounded physical time produces one of the two legal source stages or the terminal shape. -/
theorem clock_shape_legal {n R : ℕ} (hn : 0 < n) (t : Fin (clockLength n R + 1)) :
    LegalShape (clockShape t) := by
  let r := t.val / (2 * n)
  let k := t.val % (2 * n)
  have hp : 0 < 2 * n := by omega
  have hSplit : k + 2 * n * r = t.val := Nat.mod_add_div t.val (2 * n)
  have hk : k < 2 * n := Nat.mod_lt _ hp
  have ht : t.val ≤ 2 * n * R := Nat.le_of_lt_succ t.isLt
  have hr : r ≤ R := by
    by_contra h
    have hmult := Nat.mul_le_mul_left (2 * n) (show R + 1 ≤ r by omega)
    rw [Nat.mul_succ] at hmult
    omega
  by_cases hEnd : r = R
  · have hZero : k = 0 := by rw [hEnd] at hSplit; omega
    change LegalShape (if k ≤ n then downShape r k else upShape r (k - n))
    rw [hEnd, hZero, ite_eq_left (Nat.zero_le n)]
    exact LegalShape.terminal
  · have hr' : r < R := by omega
    change LegalShape (if k ≤ n then downShape r k else upShape r (k - n))
    split
    · exact LegalShape.downward r k hr' (by assumption)
    · exact LegalShape.upward r (k - n) hr' (by omega) (by omega)

/-- The legal source shapes are exactly the image of the bounded clock. -/
theorem legal_shape_iff_time {n R : ℕ} (hn : 0 < n) (shape : Shape n R) :
    LegalShape shape ↔ ∃ t : Fin (clockLength n R + 1), clockShape t = shape := by
  constructor
  · intro h
    cases h with
    | downward r k hr hk =>
      let kr : Fin (2 * n) := ⟨k, by omega⟩
      refine ⟨roundTime ⟨r, hr⟩ kr, ?_⟩
      rw [clock_shape_round hn]
      exact ite_eq_left hk
    | upward r k hr hk hkn =>
      let kr : Fin (2 * n) := ⟨n + k, by omega⟩
      refine ⟨roundTime ⟨r, hr⟩ kr, ?_⟩
      rw [clock_shape_round hn]
      have hk' : ¬ kr.val ≤ n := by dsimp [kr]; omega
      rw [ite_eq_right hk']
      simp [kr]
    | terminal =>
      exact ⟨Fin.last _, clock_shape_terminal hn⟩
  · rintro ⟨t, rfl⟩
    exact clock_shape_legal hn t

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
