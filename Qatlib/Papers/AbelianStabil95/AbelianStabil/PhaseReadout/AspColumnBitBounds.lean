/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspColumnReduction
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Intermediate bit lengths of triangular column normalization

[Kitaev1995], Section 1, Equation (1). For a supplied triangular
basis with entries bounded by the modulus, the actual descending
normalization uses one division per active coordinate. Its
vectors and Euclidean quotients have polynomial bit lengths in
the binary input dimensions.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Input vectors visited by the descending remainder procedure,
including the original and final column vectors. -/
def aspUpperTrace {k : ℕ} (B : Fin k → AspLattice k) : ℕ → AspLattice k → List (AspLattice k)
  | 0, v => [v]
  | m+1, v => v :: (if h : m < k then
      let j : Fin k := ⟨m,h⟩
      aspUpperTrace B m (v - (v j / B j j) • B j)
    else aspUpperTrace B m v)

/-- The trace represents all input vectors and the returned value of
the actual recursive remainder normalization. -/
theorem asp_upper_trace_last {k : ℕ} (B : Fin k → AspLattice k) (m : ℕ) (v : AspLattice k) :
    (aspUpperTrace B m v).getLast? = some (aspReduceUpper B m v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < k <;>
      simp [aspUpperTrace, aspReduceUpper, h, List.getLast?_cons, ih]

/-- The trace contains a vector per recursive iteration, followed
by the final vector. If the range fits the register, there is one
active coordinate update per iteration. -/
theorem asp_upper_trace_length {k : ℕ} (B : Fin k → AspLattice k) (m : ℕ) (v : AspLattice k) :
    (aspUpperTrace B m v).length = m+1 := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < k <;> simp [aspUpperTrace, h, ih]

/-- Every trace vector has magnitude at most the initial bound
times `(D+1)^m`, where `D` bounds the triangular columns. -/
theorem asp_upper_trace_magnitude {k D : ℕ} (B : Fin k → AspLattice k)
    (hB : ∀ j i, (B j i).natAbs ≤ D) (m : ℕ) (v : AspLattice k)
    (X : ℕ) (hv : ∀ i, (v i).natAbs ≤ X) :
    ∀ w ∈ aspUpperTrace B m v, ∀ i, (w i).natAbs ≤ X*(D+1)^m := by
  induction m generalizing v X with
  | zero =>
    intro w hw i
    simp only [aspUpperTrace, List.mem_singleton] at hw
    subst w
    simpa using hv i
  | succ m ih =>
    have hmul : X ≤ X*(D+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hpow : X*(D+1) ≤ X*(D+1)^(m+1) := by
      exact Nat.mul_le_mul_left _ (by simpa using
        (Nat.pow_le_pow_right (Nat.succ_pos D) (show 1 ≤ m+1 by omega)))
    intro w hw i
    simp only [aspUpperTrace, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact (hv i).trans (hmul.trans hpow)
    · by_cases h : m < k
      · let j : Fin k := ⟨m,h⟩
        let v' := v - (v j / B j j) • B j
        rw [dite_eq_left h] at hw
        change w ∈ aspUpperTrace B m v' at hw
        have hnew (t : Fin k) : (v' t).natAbs ≤ X*(D+1) := by
          change (v t - (v j / B j j)*B j t).natAbs ≤ _
          calc
            _ ≤ (v t).natAbs + ((v j / B j j)*B j t).natAbs := Int.natAbs_sub_le _ _
            _ = (v t).natAbs + (v j / B j j).natAbs * (B j t).natAbs := by rw [Int.natAbs_mul]
            _ ≤ X+X*D := Nat.add_le_add (hv t)
              (Nat.mul_le_mul ((Int.natAbs_ediv_le_natAbs _ _).trans (hv j)) (hB j t))
            _ = _ := by ring
        exact (ih v' (X*(D+1)) hnew w hw i).trans_eq (by rw [pow_succ]; ring)
      · rw [dite_eq_right h] at hw
        have hp : (D+1)^m ≤ (D+1)^(m+1) :=
          Nat.pow_le_pow_right (Nat.succ_pos D) (Nat.le_succ m)
        exact (ih v X hv w hw i).trans (Nat.mul_le_mul_left _ hp)

/-- If all input entries have magnitude at most `2^n`, each
intermediate vector entry and each corresponding integer quotient
uses at most `n+(n+1)*m+1` magnitude bits. A separate sign bit
suffices for the signed arithmetic of each step. -/
theorem asp_upper_trace_bit_bound {k : ℕ} (B : Fin k → AspLattice k) (n m : ℕ)
    (hB : ∀ j i, (B j i).natAbs ≤ 2^n) (v : AspLattice k)
    (hv : ∀ i, (v i).natAbs ≤ 2^n)
    (w : AspLattice k) (hw : w ∈ aspUpperTrace B m v) (i : Fin k) :
    (w i).natAbs.size ≤ n+(n+1)*m+1 ∧
      (∀ z : ℤ, ((w i)/z).natAbs.size ≤ n+(n+1)*m+1) := by
  have hsmall := asp_upper_trace_magnitude (D := 2^n) B hB m v (2^n) hv w hw i
  have hD : 2^n+1 ≤ 2^(n+1) := by
    rw [pow_succ]
    have h : 0 < 2^n := by positivity
    omega
  have hW : (w i).natAbs ≤ 2^(n+(n+1)*m) := by
    calc
      _ ≤ 2^n*(2^n+1)^m := hsmall
      _ ≤ 2^n*(2^(n+1))^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD m)
      _ = _ := by rw [pow_add (2 : ℕ) n ((n+1)*m), pow_mul]
  have hsize : (w i).natAbs.size ≤ n+(n+1)*m+1 := by
    apply Nat.size_le.mpr
    refine hW.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  exact ⟨hsize, fun z => (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ z)).trans hsize⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
