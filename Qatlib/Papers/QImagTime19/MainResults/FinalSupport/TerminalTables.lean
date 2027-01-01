/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.TerminalBudget
public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable

@[expose] public section

/-!
# Terminal information sufficient for local comparisons

First take the four Pauli entries at each site. They determine which
sites fail the single-qubit test. One further complete table on those
sites suffices to control every local readout. The data refer to the
target itself. This says nothing about obtaining those data from H.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open Resource.PauliTable CorrelationStep

variable {N d s : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {C ε : ℝ}
  {ψ φ : State (Bits N)}

/-- A complete exact moment table on a physical set. -/
def table (ψ : State (Bits N)) (S : Finset (Fin N)) :=
  moments S (marginal S ψ)

/-- The subset selected by the singleton tests. -/
def selected (s : ℕ) (ε : ℝ) (ψ : State (Bits N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => ¬ PureEnough (copies s ε : ℝ)⁻¹ ψ i

theorem mem_selected {i : Fin N} :
    i ∈ selected s ε ψ ↔ ¬ PureEnough (copies s ε : ℝ)⁻¹ ψ i := by
  classical
  simp [selected]

/-- The bound for the number of sites at which a joint table is needed. -/
theorem selected_size (s : ℕ) (ε : ℝ) (hC : 0 < C) (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ) :
    (selected s ε ψ).card ≤ budget d C (copies s ε : ℝ)⁻¹ := by
  have h : (1:ℝ) ≤ copies s ε := by exact_mod_cast copies_pos s ε
  obtain ⟨E,_,hb,he⟩ := exceptions hC (inv_pos.mpr (zero_lt_one.trans_le h))
    (inv_le_one_of_one_le₀ h) hψ hc Finset.univ
  refine (Finset.card_le_card (show selected s ε ψ ⊆ E from ?_)).trans hb
  intro i hi
  by_contra hn
  exact mem_selected.mp hi (he i (Finset.mem_univ _) hn)

/-- Count the singleton entries and one full joint table, including
each identity entry. -/
theorem data_size (s : ℕ) (ε : ℝ) (hC : 0 < C) (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ) :
    (∑ i : Fin N, Fintype.card (Label {i})) + Fintype.card (Label (selected s ε ψ)) ≤
      4 * N + 4 ^ budget d C (copies s ε : ℝ)⁻¹ := by
  simp only [entries,Finset.card_singleton,pow_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  rw [mul_comm N]
  exact Nat.add_le_add le_rfl (Nat.pow_le_pow_right (by decide) (selected_size s ε hC hψ hc))

theorem table_eq {S : Finset (Fin N)} (h : table ψ S = table φ S) :
    marginal S ψ = marginal S φ := by
  simpa only [table,recovery] using congrArg (reconstruct S) h

theorem qubit_eq {i : Fin N} (h : table ψ {i} = table φ {i}) : qubit ψ i = qubit φ i := by
  rw [qubit,qubit,table_eq h]

/-- The second query set is itself determined by the first stage. -/
theorem selected_eq (s : ℕ) (ε : ℝ) (h : ∀ i, table ψ {i} = table φ {i}) :
    selected s ε ψ = selected s ε φ := by
  ext i
  simp only [mem_selected,PureEnough,qubit_eq (h i)]

/-- Even without a clustering assumption on the second state, agreeing
on the two stages controls the entire family of small readouts. -/
theorem same_tables (s : ℕ) (hε : 0 < ε) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (h₁ : ∀ i, table ψ {i} = table φ {i})
    (h₂ : table ψ (selected s ε ψ) = table φ (selected s ε ψ)) :
    ∀ connected, MarginalsWithin connected ψ φ s ε := by
  let r := Real.sqrt ((copies s ε : ℝ)⁻¹)
  have hg (i : Fin N) (hi : i ∉ selected s ε ψ) : ∃ a : State Bool, ‖a‖ = 1 ∧
      ‖ψ - act (wire i (ray a)) ψ‖ ≤ r ∧ ‖φ - act (wire i (ray a)) φ‖ ≤ r := by
    obtain ⟨a,ha,h⟩ := not_not.mp (mt mem_selected.mpr hi)
    refine ⟨a,ha,Real.le_sqrt_of_sq_le ?_,Real.le_sqrt_of_sq_le ?_⟩
    · rw [discarded i hψ ha]
      linarith
    · rw [discarded i hφ ha,← qubit_eq (h₁ i)]
      linarith
  intro _ S _ hs
  exact (small_readout hψ hφ (Real.sqrt_nonneg _) (table_eq h₂) hg S).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans (enough_copies s hε))

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
