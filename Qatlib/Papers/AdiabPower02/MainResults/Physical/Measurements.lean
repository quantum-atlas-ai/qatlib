/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.AnswerBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From one physical oracle call to each entry of the cached transcript

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
variable {n m b : ℕ}


namespace Queries

open Theorem2

/-- One invocation on a fresh zero answer register, followed by a computational
basis measurement of both registers. -/
def experiment (U : Matrix (Reg n × Reg b) (Reg n × Reg b) ℂ) (I : Finset (Fin n))
    (v : Reg n × Reg b) :=
  BornProb (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket
    (address I,fun _ => false))) v

/-- A transcript is possible exactly when each query in the list has one
recorded outcome with positive probability. There is no access to the clause
list in this definition. -/
def Possible (U : Matrix (Reg n × Reg b) (Reg n × Reg b) ℂ) :
    List (Finset (Fin n)) → List (Finset (Fin n) × ℤ) → Prop
  | [], [] => True
  | I :: qs, pair :: rest =>
      (∃ v, 0 < experiment U I v ∧ pair = (I,(Nat.ofBits v.2:ℤ))) ∧ Possible U qs rest
  | _, _ => False

/-- The observed result is a point mass for the actual reversible oracle. -/
theorem deterministic (p : Fin m → Finset (Fin n) → Bool) (I : Finset (Fin n))
    (v : Reg n × Reg (m.log2+1)) :
    experiment (outputOracle (bits p)) I v =
      if v = (address I,bits p (address I)) then 1 else 0 := by
  rw [experiment,clean,bornProb_ket]

/-- The feasible transcripts form a singleton for every list of queries,
with no assumption that the list already has the intended size. -/
theorem unique_log (p : Fin m → Finset (Fin n) → Bool) (qs : List (Finset (Fin n)))
    (t : List (Finset (Fin n) × ℤ)) :
    Possible (outputOracle (bits p)) qs t ↔ t = ask (violations p) qs := by
  induction qs generalizing t with
  | nil => cases t <;> simp [Possible,ask]
  | cons I qs ih =>
    cases t with
    | nil => simp [Possible,ask]
    | cons pair rest =>
      rw [Possible,ih]
      change (_ ∧ _) ↔ pair :: rest = (I,violations p I) :: ask (violations p) qs
      rw [List.cons.injEq]
      refine and_congr ?_ Iff.rfl
      constructor
      · rintro ⟨v,hv,h⟩
        rw [deterministic] at hv
        split at hv
        · rename_i he
          rw [he] at h
          simpa only [read_bits,support_address] using h
        · exact False.elim (lt_irrefl _ hv)
      · intro h
        refine ⟨(address I,bits p (address I)),by simp [deterministic],?_⟩
        simpa only [read_bits,support_address] using h

/-- Every admissible measurement transcript has the prescribed call count
for every address. -/
theorem measured_once (p : Fin m → Finset (Fin n) → Bool)
    {t : List (Finset (Fin n) × ℤ)}
    (h : Possible (outputOracle (bits p)) (schedule n) t) (I : Finset (Fin n)) :
    (t.map Prod.fst).count I = if I.card ≤ 3 then 1 else 0 := by
  rw [(unique_log p _ _).mp h]
  exact once _ _

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
