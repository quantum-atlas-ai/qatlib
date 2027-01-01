/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Measurements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One nonadaptive measurement transcript for a complete solution list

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

/-- The postprocessing stage examines all assignments with the stored
answers as its only input. -/
def enumerate (t : List (Finset (Fin n) × ℤ)) :=
  ((Finset.univ : Finset (Fin n)).powerset).filter (fun I => recover t I = 0)

/-- Every solution is retained, including all solutions in a degenerate instance. -/
theorem solution_list (p : Fin m → Finset (Fin n) → Bool) (A : Fin m → Finset (Fin n))
    (ha : ∀ j, (A j).card ≤ 3) (hp : ∀ j I, p j I = p j (I ∩ A j))
    {t : List (Finset (Fin n) × ℤ)}
    (h : Possible (outputOracle (bits p)) (schedule n) t) :
    enumerate t = Finset.univ.filter (fun I => ∀ j, p j I = true) := by
  rw [(unique_log p _ _).mp h]
  ext I
  simp [enumerate,(instances p A ha hp).2.1,no_violations]

/-- The exact candidate-space size is exponential. The decoder performs no
more oracle calls while processing these candidates. -/
theorem enumeration_size (n : ℕ) :
    (Finset.univ : Finset (Fin n)).powerset.card = 2^n := by simp

/-- The unique measured transcript both recovers the complete indexed cost
and decides satisfiability. Repeated clauses are separate occurrences. -/
theorem measured_sat (Φ : Fin m → Finset (Literal n)) (hΦ : ∀ j, (Φ j).card ≤ 3) :
    let p := fun j => clauseSat (Φ j)
    ∃! t : List (Finset (Fin n) × ℤ),
      Possible (outputOracle (bits p)) (schedule n) t ∧
      t.length = 1+n+n.choose 2+n.choose 3 ∧
      (∀ I, (t.map Prod.fst).count I = if I.card ≤ 3 then 1 else 0) ∧
      (∀ I, recover t I = violations p I) ∧
      (accepts t = true ↔ ∃ I, ∀ j, p j I = true) ∧
      enumerate t = Finset.univ.filter (fun I => ∀ j, p j I = true) := by
  intro p
  let t := ask (violations p) (schedule n)
  have hh : Possible (outputOracle (bits p)) (schedule n) t := (unique_log p _ _).mpr rfl
  obtain ⟨hs,hc,hd⟩ := repeated Φ hΦ
  refine ⟨t,⟨hh,hs,measured_once p hh,hc,hd,?_⟩,fun u hu => (unique_log p _ _).mp hu.1⟩
  exact solution_list p (fun j => clauseVars (Φ j))
    (fun j => Finset.card_image_le.trans (hΦ j)) (fun j I => clauseSat_inter_vars (Φ j) I) hh

/-- The measured cost is independent of how many satisfying assignments
survive the subsequent enumeration. -/
theorem measured_budget (hn : 1 ≤ n) (p : Fin m → Finset (Fin n) → Bool)
    {t : List (Finset (Fin n) × ℤ)}
    (h : Possible (outputOracle (bits p)) (schedule n) t) :
    t.length ≤ 4*n^3 ∧ t.length * (m.log2 + 1) ≤ 4*n^3 * (m.log2 + 1) := by
  rw [(unique_log p _ _).mp h]
  exact ⟨cubic hn _,Nat.mul_le_mul_right _ (cubic hn _)⟩

/-- When m is positive, the chosen reply width is minimal for the range
0 through m. At m=0 the representation retains one unused zero wire. -/
theorem minimal (hm : 0 < m) :
    m < 2^(m.log2+1) ∧ ∀ b : ℕ, m < 2^b → m.log2+1 ≤ b := by
  refine ⟨Nat.lt_log2_self,?_⟩
  intro b hb
  by_contra! h
  exact hb.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ m.log2)).trans
    (Nat.log2_self_le hm.ne'))

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
