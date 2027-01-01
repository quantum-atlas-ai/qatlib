/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Word
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Trials
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite output for the bounded-occurrence phase problem

For each positive occurrence parameter there is one finite sign program
for every number of qubits and equations. It receives only integer
coefficients. The witness is part of the real decoding theorem.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial Hermite
open GridBound (width)

/-- The actual output word from the input cells. -/
def run (D : ℕ) (t : Finset Test) (U : Coefficients (cap t)) (K : ℕ)
    (read : (↥t → Ordering) → Code (order D)) {n : ℕ} (A : E3Instance n) :=
  read (signs D K U t (cells D A))

/-- For fixed D, internal phases are inverse cosines of identified real
algebraic roots. The endpoints have their own symbol. -/
theorem exact_program (D : ℕ) (hd : 0 < D) :
    ∃ (t : Finset Test) (U : Coefficients (cap t)) (K : ℕ)
      (read : (↥t → Ordering) → Code (order D)),
      ∀ {n : ℕ} (A : E3Instance n), A.BoundedOccurrence D → 0 < A.numEquations →
        let z := run D t U K read A
        ∃ γ, represents D A z γ ∧ (∀ η, represents D A z η → η = γ) ∧
          |γ| ≤ width D ∧ ∀ φ : ℝ, |φ| ≤ width D →
            qaoaExp A φ (Real.pi/4) ≤ qaoaExp A γ (Real.pi/4) := by
  obtain ⟨t,read,h⟩ := symbolic D hd
  obtain ⟨U,K,g⟩ := signs_exact hd t
  refine ⟨t,U,K,read,?_⟩
  intro n A hb hm
  have v := h A hb
  rw [← g] at v
  exact valid_output hb hd hm v

/-- The polynomial for the prime search interval. -/
def primeBudget {d : ℕ} (D K e : ℕ) (U : Coefficients d) : ℕ[X] :=
  2 * (C K + 6 * (C (matrixSize U) * (2 + X * C (fee D))^e) + 1)

/-- The upper endpoint of the integer search. -/
theorem primeBudget_eval {d : ℕ} (D K e : ℕ) (U : Coefficients d) (m : ℕ) :
    (primeBudget D K e U).eval m = upper D K e U m := by
  simp [primeBudget,upper,budget]

/-- The polynomial majorizing the parameter of all dense arithmetic. -/
def scaleBudget {d : ℕ} (D K e : ℕ) (U : Coefficients d) : ℕ[X] :=
  let M := 100*D
  let N := 2*d
  let f := kernel M N
  let p := primeBudget D K e U
  C (2 + M + M*N^2 + height f) + p * C (1 + f.natDegree) + p

/-- Exact evaluation of the size envelope. -/
theorem scaleBudget_eval {d : ℕ} (D K e : ℕ) (U : Coefficients d) (m : ℕ) :
    (scaleBudget D K e U).eval m = scale (100*D) (2*d) (upper D K e U m) := by
  simp [scaleBudget, primeBudget_eval, scale, size]

/-- Polynomial bound in the number of equations on the magnitude bits
of each integer comparison. -/
def bitBudget {d : ℕ} (D K e : ℕ) (U : Coefficients d) : ℕ[X] :=
  let L := scaleBudget D K e U
  L * (8*L+4) + 1

/-- The displayed bit polynomial has the claimed specialization. -/
theorem bitBudget_eval {d : ℕ} (D K e : ℕ) (U : Coefficients d) (m : ℕ) :
    (bitBudget D K e U).eval m = digits (scale (100*D) (2*d) (upper D K e U m)) := by
  simp [bitBudget, scaleBudget_eval, digits]

/-- The arithmetic program for each test, a bounded search for its prime
and the bit envelope for its comparison product all hold simultaneously. -/
theorem resources (D K : ℕ) (t : Finset Test) (U : Coefficients (cap t)) :
    ∃ e : ℕ, ∀ {n : ℕ} (A : E3Instance n), A.BoundedOccurrence D → ∀ i : ↥t,
      let q := instantiate (cells D A) i.val
      let a := transform U q
      (∀ j ≤ cap t, (∃ k ≤ e, Program (i.val.coeff j) k) ∧
        (q.coeff j).natAbs ≤ budget D A.numEquations ^ e) ∧
      nextPrime (K + mass (weights a)) ≤ (primeBudget D K e U).eval A.numEquations ∧
      (integerValue (100*D) (2*cap t) K (shifted (pivot a)) (weights a)).natAbs <
        2^(bitBudget D K e U).eval A.numEquations := by
  obtain ⟨e,g⟩ := uniform_program t
  refine ⟨e, ?_⟩
  intro n A hb i
  have h := fun j hj => (g i j hj).2 hb
  refine ⟨fun j hj => ⟨(g i j hj).1,h j hj⟩,?_,?_⟩
  · rw [primeBudget_eval]
    exact query_prime K U _ h
  rw [bitBudget_eval]
  exact query_digits K U _ h

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
