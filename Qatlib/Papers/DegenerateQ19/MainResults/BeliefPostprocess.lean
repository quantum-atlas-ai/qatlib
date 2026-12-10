/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonOrdered
public import Qatlib.Papers.DegenerateQ19.MainResults.PauliDecoder
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# Belief-propagation hard decisions and qOSD post-processing

[DegenerateQ19], Algorithm 3, takes four soft values per qubit and
returns the most likely Pauli word immediately when its syndrome is
correct. Otherwise it sorts qubit pairs by reliability and applies
qOSD with the paired-site weight. The soft values are inputs, as
permitted by the source's separation of the two decoder stages.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.ErrorCorrection.LogicalOps.BinarySymplectic (PauliVec omega)

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {n : ℕ} {R P : Type*} [LinearOrder P]

/-- Each phase-free Pauli symbol has an X bit and a Z bit. -/
abbrev PauliSymbol := Bool × Bool

/-- A maximizing symbol for arbitrary supplied soft values. -/
noncomputable def hardPauliSymbol (soft : PauliSymbol → P) : PauliSymbol :=
  Classical.choose (Finset.univ.exists_max_image soft ⟨(false, false), Finset.mem_univ _⟩)

/-- The selected hard symbol has maximal soft value. -/
theorem hard_pauli_symbol_max (soft : PauliSymbol → P) (b : PauliSymbol) :
    soft b ≤ soft (hardPauliSymbol soft) :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image soft ⟨(false, false), Finset.mem_univ _⟩)).2 b (Finset.mem_univ _)

/-- Make one hard Pauli decision at each qubit from its four soft values. -/
noncomputable def hardPauliWord (soft : Fin n → PauliSymbol → P) : PauliVec n :=
  (fun i => if (hardPauliSymbol (soft i)).1 then 1 else 0,
    fun i => if (hardPauliSymbol (soft i)).2 then 1 else 0)

/-- The reliability used by the source's simulations is the identity
symbol's soft value. -/
def identityReliability (soft : Fin n → PauliSymbol → P) (i : Fin n) : P :=
  soft i (false, false)

/-- Sort the physical qubits by the supplied reliability. -/
def reliabilityOrder (reliability : Fin n → P) : List (Fin n) :=
  (List.finRange n).mergeSort fun i j => decide (reliability i ≤ reliability j)

/-- The qubit order is sorted from least to most reliable. -/
theorem reliability_order_sorted (reliability : Fin n → P) :
    (reliabilityOrder reliability).Pairwise (fun i j => reliability i ≤ reliability j) := by
  have h := List.pairwise_mergeSort (le := fun i j => decide (reliability i ≤ reliability j))
    (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b => by rcases le_total (reliability a) (reliability b) with h | h <;> simp [h])
    (List.finRange n)
  exact h.imp (fun hij => of_decide_eq_true hij)

/-- Place the paired X and Z coordinates next to each other in qubit reliability order. -/
def reliabilityPairOrder (reliability : Fin n → P) : List (Fin n × Bool) :=
  (reliabilityOrder reliability).product [false, true]

/-- The binary order visits every coordinate exactly once. -/
theorem reliability_pair_order_spec (reliability : Fin n → P) :
    (∀ i, i ∈ reliabilityPairOrder reliability) ∧ (reliabilityPairOrder reliability).Nodup := by
  have hn : (reliabilityOrder reliability).Nodup :=
    (List.mergeSort_perm (List.finRange n) _).nodup_iff.mpr (List.nodup_finRange n)
  refine ⟨?_, hn.product (by simp)⟩
  rintro ⟨i, b⟩
  cases b <;> simp [reliabilityPairOrder, reliabilityOrder]

variable [Fintype R] [DecidableEq R]

/-- Keep the hard decision if its syndrome agrees. Otherwise run the
Gaussian implementation of qOSD on the reliability-ordered paired bits. -/
noncomputable def beliefOsd (checks : R → PauliVec n) (rows : List R) (s : Bits R)
    (soft : Fin n → PauliSymbol → P) (reliability : Fin n → P) (w : ℕ) : PauliVec n :=
  let hard := hardPauliWord soft
  if (pauliCheck checks).mulVec (pauliBits hard) = s then hard
  else
    let result := echelonOrderedSearch (pauliCheck checks) rows (reliabilityPairOrder reliability)
      s (pauliBits hard) w (symplecticWeight ∘ pauliOfBits)
    pauliOfBits result.candidate

/-- On feasible inputs, either branch of belief post-processing has the
specified stabilizer syndrome. -/
theorem belief_osd_syndrome (checks : R → PauliVec n) (rows : List R) (s : Bits R)
    (hrows : ∀ r, r ∈ rows) (hs : s ∈ Set.range (pauliCheck checks).mulVec)
    (soft : Fin n → PauliSymbol → P) (reliability : Fin n → P) (w : ℕ) (r : R) :
    omega (checks r) (beliefOsd checks rows s soft reliability w) = s r := by
  unfold beliefOsd
  dsimp only
  split
  · rename_i he
    rw [← congrFun he r, pauli_check_syndrome]
    rfl
  · rw [← pauli_check_syndrome]
    have hs' := reliability_pair_order_spec reliability
    exact congrFun (echelon_ordered_search_spec (pauliCheck checks) rows
      (reliabilityPairOrder reliability) hrows hs'.1 hs'.2 s hs (pauliBits (hardPauliWord soft))
      w (symplecticWeight ∘ pauliOfBits)).1 r

end Qatlib.Papers.DegenerateQ19.MainResults
