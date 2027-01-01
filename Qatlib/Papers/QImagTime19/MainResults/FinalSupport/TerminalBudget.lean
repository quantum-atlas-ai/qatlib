/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Terminal
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SiteBudget
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Terminal approximation with a block size independent of the term count

Apply the all-domain clustering hypothesis of Eq. (24) to the final
pure state. The exceptional sites and a purification of their marginal
fit in one joint block of a size determined by d, C, s and ε alone.
The argument supplies an existence bound on the number of wires,
with no claim on the block diameter or on computing the final data.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open CorrelationStep

/-- Number of disjoint positions reserved for the purification bits. -/
def copies (s : ℕ) (ε : ℝ) : ℕ := max 1 ⌈(8 * s / ε)^2⌉₊

/-- Upper bound for the exceptional block and its purification. -/
def blockBudget (d : ℕ) (C : ℝ) (s : ℕ) (ε : ℝ) : ℕ :=
  let t := copies s ε
  let b := budget d C (t:ℝ)⁻¹
  b + t * (b + 1)

theorem copies_pos (s : ℕ) (ε : ℝ) : 0 < copies s ε := Nat.succ_le_iff.mp (le_max_left _ _)

/-- The rounding ensures the local trace error fits the full tolerance,
including when the only admissible readout is empty. -/
theorem enough_copies (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (s:ℝ) * (8 * Real.sqrt ((copies s ε : ℝ)⁻¹)) ≤ ε := by
  let t := copies s ε
  have ht : 0 < (t:ℝ) := by exact_mod_cast copies_pos s ε
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h : (8 * (s:ℝ) / ε)^2 ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h' := (div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le h)
  rw [Real.sqrt_inv,← mul_assoc,← div_eq_mul_inv]
  exact (div_le_iff₀ hs).mpr (by linarith only [h'])

variable {N d : ℕ} {C ε : ℝ} {A : Finset (Fin N)} {p : Fin N ↪ (Fin d → ℤ)}
  {ψ : State (Bits N)} {u : Fin N → State Bool}

/-- The terminal pure output, simultaneously valid on all regions of
size at most s. The input specifies any inactive qubits to keep in their
original directions outside of the joint block. -/
theorem clustered_terminal (s : ℕ) (hC : 0 < C) (hε : 0 < ε) (hψ : ‖ψ‖ = 1)
    (hc : Clustering p C ψ) (hu : ∀ i, ‖u i‖ = 1)
    (ho : ∀ i, i ∉ A → (inner ℂ (u i) (act (qubit ψ i) (u i))).re = 1) :
    ∃ (B : Finset (Fin N)) (b : (B → Bool) → ℂ) (a : Fin N → State Bool) (χ : State (Bits N)),
      B.card ≤ blockBudget d C s ε ∧ (∀ i, ‖a i‖ = 1) ∧ (∀ i, i ∉ A → a i = u i) ∧
      ‖χ‖ = 1 ∧ (∀ x, amp χ x = b (fun j : B => x j) * ∏ i ∈ Bᶜ, amp (a i) (x i)) ∧
      ∀ connected, MarginalsWithin connected ψ χ s ε := by
  let t := copies s ε
  have ht : 0 < t := copies_pos _ _
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have h₁ : (t:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ht)
  obtain ⟨E,_,he,hg⟩ := exceptions hC (inv_pos.mpr hp) h₁ hψ hc A
  obtain ⟨B,b,a,χ,hb,ha,ha',hχ,hx,hl⟩ := terminal ht hψ hu ho hg
  refine ⟨B,b,a,χ,hb.trans (Nat.add_le_add he (Nat.mul_le_mul_left t
    (Nat.add_le_add_right he 1))),ha,ha',hχ,hx,?_⟩
  intro _ S _ hs
  exact (hl S).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (by positivity)).trans (enough_copies s hε))

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
