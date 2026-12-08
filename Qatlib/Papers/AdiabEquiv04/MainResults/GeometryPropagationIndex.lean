/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryGammaPropagation

@[expose] public section

/-!
# All source steps in the geometrical gamma basis

[AharonovEtAl2007Adiabatic], Claim 4.4, indexes propagation by
the clock transition, including the first and last edges.
Euclidean division recovers the round, then the position in
the downward or upward sweep determines the physical term.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The quotient of the absolute step number is the source round. -/
def propagationRound {n R : ℕ} (h : 2 ≤ n) (l : Fin (clockLength n R)) : Fin R :=
  ⟨l.val / (2 * n), (Nat.div_lt_iff_lt_mul (show 0 < 2 * n by omega)).mpr (by
    simpa only [clockLength, Nat.mul_comm R] using l.isLt)⟩

/-- Recover the physical downward slot from the first half of a round. -/
def downwardAt {n R : ℕ} (h : 2 ≤ n) (l : Fin (clockLength n R))
    (hl : l.val % (2 * n) < n) : DownwardStep n R :=
  ⟨propagationRound h l, ⟨l.val % (2 * n), hl⟩, h⟩

/-- Recover the physical upward slot from the second half of a round. -/
def returnAt {n R : ℕ} (h : 2 ≤ n) (l : Fin (clockLength n R))
    (hl : ¬ l.val % (2 * n) < n) : ReturnStep n R :=
  ⟨propagationRound h l, l.val % (2 * n) - n + 1, by omega, by
    have hm := Nat.mod_lt l.val (show 0 < 2 * n by omega)
    omega, h⟩

/-- The selected downward slot starts exactly at the given edge's left endpoint. -/
private theorem downward_before_time {n R : ℕ} (h : 2 ≤ n) (l : Fin (clockLength n R))
    (hl : l.val % (2 * n) < n) : (downwardAt h l hl).beforeTime = l.castSucc := by
  apply Fin.ext
  change 2 * n * (l.val / (2 * n)) + l.val % (2 * n) = l.val
  rw [Nat.add_comm, Nat.mod_add_div]

/-- The selected upward slot starts exactly at the given edge's left endpoint. -/
private theorem return_before_time {n R : ℕ} (h : 2 ≤ n) (l : Fin (clockLength n R))
    (hl : ¬ l.val % (2 * n) < n) : (returnAt h l hl).beforeTime = l.castSucc := by
  apply Fin.ext
  change 2 * n * (l.val / (2 * n)) + (n + (l.val % (2 * n) - n + 1) - 1) = l.val
  have hm := Nat.mod_add_div l.val (2 * n)
  omega

/-- The corrected source propagation term at the zero-based absolute gate index. -/
def propagationAt {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R)
    (l : Fin (clockLength n R)) : Hamiltonian (Basis n R) :=
  if hl : l.val % (2 * n) < n then (downwardAt h l hl).propagation C
  else (returnAt h l hl).propagation

/-- Claim 4.4 in gamma coordinates for every physical propagation term, including the endpoints. -/
theorem propagation_at_gamma {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R)
    (l : Fin (clockLength n R)) :
    gammaCompression (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) C (propagationAt h C l) =
      gateEdge l.castSucc l.succ 1 := by
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  change gammaCompression hn C (propagationAt h C l) = _
  by_cases hl : l.val % (2 * n) < n
  · rw [propagationAt, dite_eq_left hl, (downwardAt h l hl).gamma_compression hn C]
    have hb := downward_before_time h l hl
    have ha : (downwardAt h l hl).afterTime = l.succ := by
      apply Fin.ext
      exact (downwardAt h l hl).after_time_succ.trans
        (congrArg (fun i => i.val + 1) hb)
    rw [ha, hb]
  · rw [propagationAt, dite_eq_right hl, (returnAt h l hl).gamma_compression hn C]
    have hb := return_before_time h l hl
    have ha : (returnAt h l hl).afterTime = l.succ := by
      apply Fin.ext
      change (returnAt h l hl).beforeTime.val + 1 = l.val + 1
      exact congrArg (fun i => i.val + 1) hb
    rw [ha, hb]

/-- A fixed input label has the same scalar path edge, and distinct labels have zero mixing. -/
theorem propagation_at_gamma_entry {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R)
    (l : Fin (clockLength n R)) (t u : Fin (clockLength n R + 1)) (x y : CompBasis n) :
    gammaCompression (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) C (propagationAt h C l)
        (t, x) (u, y) =
      if x = y then pathEdge l.castSucc l.succ t u else 0 := by
  rw [propagation_at_gamma]
  exact gamma_edge_entry _ _ _ _ _ _

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
