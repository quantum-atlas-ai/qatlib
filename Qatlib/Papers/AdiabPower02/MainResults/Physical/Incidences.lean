/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.SignedCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 2 in the notation of the three signed incidence counts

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

/-- The Boolean interval of a single variable consists of exactly two assignments. -/
theorem single_interval (i : Fin n) : ({i} : Finset (Fin n)).powerset = {∅,{i}} := by
  ext S
  simp [Finset.subset_singleton_iff]

variable (Φ : Fin m → Finset (Literal n))

/-- All one-index contributions come from a single negation or from
the removal of a previously violated all-positive clause. -/
theorem one_index (i : Fin n) :
    let F := violations (fun j => clauseSat (Φ j))
    signedCount Φ {i} = F {i} - F ∅ := by
  dsimp only
  rw [← counted, mobius, single_interval]
  simp
  ring

/-- The two-index count is the second difference. -/
theorem two_indices {i j : Fin n} (hij : i ≠ j) :
    let F := violations (fun j => clauseSat (Φ j))
    signedCount Φ {i,j} = F {i,j} - F {i} - F {j} + F ∅ := by
  dsimp only
  rw [← counted, mobius, Finset.sum_powerset_insert (by simp [hij]),
    single_interval]
  simp [hij]
  ring

/-- The three-index count is the third difference. -/
theorem three_indices {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F := violations (fun j => clauseSat (Φ j))
    signedCount Φ {i,j,k} =
      F {i,j,k} - F {i,j} - F {i,k} - F {j,k} + F {i} + F {j} + F {k} - F ∅ := by
  dsimp only
  rw [← counted, mobius, Finset.sum_powerset_insert (by simp [hij,hik]),
    Finset.sum_powerset_insert (by simp [hjk]),Finset.sum_powerset_insert (by simp [hjk]),
    single_interval]
  simp [hij,hik,hjk]
  ring

/-- The three signed sums and the initial value recover every assignment cost. -/
theorem incidence_expansion (ha : ∀ j, (Φ j).card ≤ 3) (I : Finset (Fin n)) :
    let F := violations (fun j => clauseSat (Φ j))
    F I = F ∅ + (∑ S ∈ I.powersetCard 1, signedCount Φ S)
      + (∑ S ∈ I.powersetCard 2, signedCount Φ S)
      + (∑ S ∈ I.powersetCard 3, signedCount Φ S) := by
  dsimp only
  have h := local_degree (fun j => clauseSat (Φ j)) (fun j => clauseVars (Φ j))
    (fun j => Finset.card_image_le.trans (ha j)) (fun j => clauseSat_inter_vars (Φ j))
  simpa only [counted] using mobius_truncation_card _ h I

/-- The cached table of a possible measured run yields the same signed incidences. -/
theorem measured_count {t : List (Finset (Fin n) × ℤ)}
    (ht : Possible (outputOracle (bits (fun j => clauseSat (Φ j)))) (schedule n) t)
    {S : Finset (Fin n)} (hs : S.card ≤ 3) :
    mobius (entry t) S = signedCount Φ S := by
  rw [(unique_log _ _ _).mp ht, coefficient _ hs, counted]

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
