/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Addressed winner certificates and quantitative query comparison

[OpenAI2026Quartic], §2.2, combines a circuit for a partial predicate with
an all-ones column and outward zero pointers. We formalize the addressed
certificate, the resulting total function, and winner uniqueness. The
finite ratio bound uses the two quantitative query estimates in Eq. (2)
as inputs.

[Paper](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/quartic-query-separation.pdf)
-/

@[expose] public section

namespace Qatlib.Papers.QuarticQuery26

/-- The marked strings, repeated address inputs and table of certificates in §2.2.
Pointers are decoded column coordinates. A pointer to the candidate column is ignored. -/
structure AddressTable (m r width gates : ℕ) where
  marks : Fin m → Fin m → Bool
  addressInput : Fin m → Fin r → Fin width → Bool
  transcript : Fin m → (Fin r → Bool) → Fin r → Fin gates → Bool
  pointer : Fin m → (Fin r → Bool) → Fin m → Fin m

/-- Outputs and internal gate values of a fixed exact circuit.
The two output gates are the definition flag and the answer bit. -/
structure AddressCircuit (width gates : ℕ) where
  evaluate : (Fin width → Bool) → Fin gates → Bool
  definedGate : Fin gates
  answerGate : Fin gates

/-- A table cell certifies a winner at its proposed address if all address evaluations
match, all answers are defined, and each other column has a supplied zero witness. -/
def WinsAt {m r width gates : ℕ} (circuit : AddressCircuit width gates)
    (table : AddressTable m r width gates) (i : Fin m) (address : Fin r → Bool) : Prop :=
  (∀ j, table.marks i j = true) ∧
    (∀ h, (∀ g, table.transcript i address h g =
        circuit.evaluate (table.addressInput i h) g) ∧
      circuit.evaluate (table.addressInput i h) circuit.definedGate = true ∧
      circuit.evaluate (table.addressInput i h) circuit.answerGate = address h) ∧
    (∀ j, j ≠ i → table.marks j (table.pointer i address j) = false)

instance {m r width gates : ℕ} (circuit : AddressCircuit width gates)
    (table : AddressTable m r width gates) (i : Fin m) (address : Fin r → Bool) :
    Decidable (WinsAt circuit table i address) := by
  unfold WinsAt
  infer_instance

/-- The total function accepts exactly those tables with a certified winning cell. -/
def addressedFunction {m r width gates : ℕ} (circuit : AddressCircuit width gates)
    (table : AddressTable m r width gates) : Bool :=
  decide (∃ i : Fin m, ∃ address : Fin r → Bool, WinsAt circuit table i address)

/-- The induced Boolean function has the source's acceptance predicate. -/
theorem addressed_function_eq_true_iff {m r width gates : ℕ}
    (circuit : AddressCircuit width gates) (table : AddressTable m r width gates) :
    addressedFunction circuit table = true ↔
      ∃ i : Fin m, ∃ address : Fin r → Bool, WinsAt circuit table i address := by
  simp only [addressedFunction, decide_eq_true_eq]

/-- Accepting cells in one column must use the same address since the circuit answers are fixed. -/
theorem address_unique {m r width gates : ℕ} {circuit : AddressCircuit width gates}
    {table : AddressTable m r width gates} {i : Fin m} {s t : Fin r → Bool}
    (hs : WinsAt circuit table i s) (ht : WinsAt circuit table i t) : s = t := by
  funext h
  exact (hs.2.1 h).2.2.symm.trans (ht.2.1 h).2.2

/-- An outward zero witness forbids two distinct accepting columns. -/
theorem winner_unique {m r width gates : ℕ} {circuit : AddressCircuit width gates}
    {table : AddressTable m r width gates} {i j : Fin m} {s t : Fin r → Bool}
    (hi : WinsAt circuit table i s) (hj : WinsAt circuit table j t) : i = j := by
  by_contra h
  exact Bool.noConfusion ((hj.1 (table.pointer i s j)).symm.trans
    (hi.2.2 j (fun hji => h hji.symm)))

/-- The source family uses `m = 2^(2t)` columns, making the pointer width `2t`. -/
def columnCount (t : ℕ) : ℕ := 2 ^ (2 * t)

/-- Since `log₂ m = 2t`, Eq. (6) uses exactly `40t` address bits. -/
def repetitionCount (t : ℕ) : ℕ := 20 * (2 * t)

/-- The concrete choice of column, pointer and repetition sizes used in §2.2. -/
theorem power_four_layout (t : ℕ) :
    columnCount t = 4 ^ t ∧ repetitionCount t = 40 * t := by
  constructor
  · rw [columnCount, pow_mul]
    rfl
  · simp [repetitionCount, ← Nat.mul_assoc]

/-- The query upper-bound profile from Eq. (2), using a supplied base-two logarithm. -/
noncomputable def quantumScale (m logM : ℝ) (b : ℕ) : ℝ := Real.sqrt m * logM ^ b

/-- The randomized lower-bound profile from Eq. (2). -/
noncomputable def randomizedScale (m logM : ℝ) (k : ℕ) : ℝ :=
  m ^ (2 - 1 / (k : ℝ)) / logM ^ 2

/-- The two supplied bounds imply a finite lower bound on the ratio for a candidate power.
The points at which the query estimates hold are inputs, as are the estimates themselves. -/
theorem query_ratio_lower_bound (m logM C c α : ℝ) (k b Q R : ℕ)
    (hm : 1 ≤ m) (hlog : 1 ≤ logM) (hα : 0 ≤ α)
    (hQ : (Q : ℝ) ≤ C * quantumScale m logM b)
    (hR : c * randomizedScale m logM k ≤ (R : ℝ)) :
    c * randomizedScale m logM k / ((1 + C) * quantumScale m logM b) ^ α ≤
      (R : ℝ) / (1 + (Q : ℝ)) ^ α := by
  have hscale : 1 ≤ quantumScale m logM b := by
    unfold quantumScale
    exact one_le_mul_of_one_le_of_one_le
      (by simpa using Real.sqrt_le_sqrt hm) (one_le_pow₀ hlog)
  have hshift : 1 + (Q : ℝ) ≤ (1 + C) * quantumScale m logM b := by
    rw [add_mul, one_mul]
    exact add_le_add hscale hQ
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + (Q : ℝ)) hshift hα
  have hpositive : 0 < (1 + (Q : ℝ)) ^ α := Real.rpow_pos_of_pos (by positivity) _
  exact (div_le_div_of_nonneg_right hR (hpositive.le.trans hpow)).trans
    (div_le_div_of_nonneg_left (by positivity) hpositive hpow)

/-- Any power below four leaves a positive exponent gap for some integer parameter. -/
theorem exists_exponent_gap {α : ℝ} (hα : α < 4) :
    ∃ k : ℕ, 2 ≤ k ∧ α / 2 < 2 - 1 / (k : ℝ) := by
  have hgap : 0 < 2 - α / 2 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 - α / 2))
  let k := max 2 n
  have hk : 2 ≤ k := le_max_left _ _
  have hkn : (n : ℝ) ≤ k := by exact_mod_cast (le_max_right 2 n)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcross := (div_lt_iff₀ hgap).mp (hn.trans_le hkn)
  have hsmall : 1 / (k : ℝ) < 2 - α / 2 :=
    (div_lt_iff₀ hkpos).mpr (by simpa only [mul_comm] using hcross)
  exact ⟨k, hk, by linarith⟩

end Qatlib.Papers.QuarticQuery26
