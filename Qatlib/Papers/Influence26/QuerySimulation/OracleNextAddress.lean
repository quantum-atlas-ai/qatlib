/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.OracleIntervalWeights
public import Qatlib.Papers.Influence26.QuerySimulation.HeavyAddressSearch

/-!
# Find an actually heavily queried oracle address from compact signed interval counts

[BlancDocterStrassleTan2026], Proposition 10.6 and Corollary 10.7. Using the exact conditional
counts makes the search deterministic. This gives a polynomial number of calls to the two
finite signed-counting predicates, without a scan of the exponentially many oracle addresses.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
open Qatlib.Papers.Influence26.OracleCompletion.PathTranscript
open Qatlib.Foundations.PureStateMath
variable {m l : ℕ}

/-- The exact integer-count-based prefix search. Its second component records the intervals queried. -/
def findHeavyAddress (port : Port m l) (gs : List (PathGate m l)) (r : Reg m)
    (fixed : List (Reg l×Bool)) (τ : ℚ) (cap : ℕ) : Option (List Bool) × List (List Bool) :=
  let result := HeavySearch.search (fun _ p => intervalEstimator port gs r fixed p) τ cap l [[]]
  (result.1.head?,result.2)

/-- Every address of threshold weight is tracked, so the first returned address has at least
half the threshold weight. Every listed request is a prefix of length at most the address
width, and the hard call cap also holds when there is no heavy coordinate. -/
theorem findHeavyAddress_spec (port : Port m l) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (r : Reg m) (fixed : List (Reg l×Bool))
    (τ : ℚ) (cap : ℕ) (hτ : 0<(τ:ℝ)) (hcap : (gs.length:ℝ)≤cap*((τ:ℝ)/2)) :
    let w (p : List Bool) : ℝ := intervalEstimator port gs r fixed p
    let result := findHeavyAddress port gs r fixed τ cap
    result.2.length≤1+2*cap*l ∧ (∀ p∈result.2,p.length≤l) ∧
      (∀ j, result.1=some j → (τ:ℝ)/2≤w j) ∧
      ((∃ j : List Bool, j.length=l ∧ (τ:ℝ)≤w j) → result.1.isSome=true) := by
  let E (p : List Bool) := intervalEstimator port gs r fixed p
  let w (p : List Bool) : ℝ := E p
  let est (_ : ℕ) := E
  have mass_eq (h : ℕ) (p : List Bool) (hp : p.length+h=l) : HeavySearch.mass w h p=w p := by
    induction h generalizing p with
    | zero => rfl
    | succ h ih =>
      have a : (p++[false]).length+h=l := by simp; omega
      have b : (p++[true]).length+h=l := by simp; omega
      rw [HeavySearch.mass,ih _ a,ih _ b]
      have hs := intervalEstimator_split port gs hg r fixed p (by omega)
      dsimp only [w,E]
      exact_mod_cast hs.symm
  have hm : HeavySearch.mass w l []≤cap*((τ:ℝ)/2) := by
    rw [mass_eq _ _ (by simp)]
    exact (intervalEstimator_range port gs hg r fixed []).2.trans hcap
  have wh := HeavySearch.width_bound est τ cap l 0 [[]] (by simp)
  have error (p : List Bool) (hp : p∈(HeavySearch.search est τ cap l [[]]).2) :
      |(est (l-p.length) p:ℝ)-HeavySearch.mass w (l-p.length) p|≤(τ:ℝ)/4 := by
    have hlen := wh p hp
    rw [mass_eq _ _ (by omega)]
    change |w p-w p| ≤ _
    simp only [sub_self,abs_zero]
    positivity
  obtain ⟨hc,hlen,hsound,hcover⟩ := HeavySearch.find_heavy_on_trace est τ l cap w hτ
    (fun p => (intervalEstimator_range port gs hg r fixed p).1) hm error
  refine ⟨hc,hlen,?_,?_⟩
  · intro j hj
    exact hsound j (List.mem_of_head? hj)
  · rintro ⟨j,hj,hweight⟩
    have hmem := hcover j hj hweight
    change (HeavySearch.search est τ cap l [[]]).1.head?.isSome=true
    cases h : (HeavySearch.search est τ cap l [[]]).1 with
    | nil => simp [h] at hmem
    | cons a as => rfl

end Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
