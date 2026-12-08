/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Reversible write-back and coherent sums

Gives write-back identities and relates finite coherent and incoherent sums
under explicit hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Qatlib.Concepts.SemidirectHSP.ReversibleWriteback

/-- Inverse multiplication identity. -/
theorem inv_mul_eq (κ : ℕ) [NeZero κ] (y : (ZMod κ)ˣ) :
    (y : ZMod κ) * ((y⁻¹ : (ZMod κ)ˣ) : ZMod κ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Writeback identity. -/
theorem writeback_eq (κ : ℕ) [NeZero κ] (y1 y2 r : ZMod κ) (u : (ZMod κ)ˣ)
    (hu : (u : ZMod κ) = y2) (h : y1 + y2 * r = 0) :
    (-y1) * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ) = r := by
  have h2 : y2 * r = -y1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  calc (-y1) * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ)
      = (y2 * r) * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ) := by rw [h2]
    _ = r * (y2 * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ)) := by ring
    _ = r * 1 := by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = r := by ring

/-- Good disjoint. -/
theorem good_disjoint {Y : Type*} (rhat : Y → ℕ) {u v : ℕ} (h : u ≠ v) :
    Disjoint {y : Y | rhat y = u} {y : Y | rhat y = v} := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  exact h (hy1.symm.trans hy2)

/-- Indicator sum upper bound one. -/
theorem indicator_sum_le_one {Y : Type*} (rhat : Y → ℕ) (p : ℕ) (y : Y) :
    (∑ u ∈ Finset.range p, if rhat y = u then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have hsub : {u ∈ Finset.range p | rhat y = u} ⊆ {rhat y} := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    simpa using hu.2.symm
  calc {u ∈ Finset.range p | rhat y = u}.card ≤ ({rhat y} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

/-- Bennett gates. -/
theorem bennett_gates (C n : ℕ) (hn : n ≤ C) : 2 * C + n ≤ 3 * C := by omega

/-- Post gate bound. -/
theorem post_gate_bound (n : ℕ) (hn : 1 ≤ n) : 14 * n ^ 2 + 2 * n ≤ 16 * n ^ 2 := by
  nlinarith

/-- Post gate bound bennett. -/
theorem post_gate_bound_bennett (n : ℕ) (hn : 3 ≤ n) :
    2 * (14 * n ^ 2 + 2 * n) + n ≤ 30 * n ^ 2 := by
  have h : 5 * n ≤ 2 * n ^ 2 := by nlinarith
  nlinarith

/-- Post vs dlp. -/
theorem post_vs_dlp (n : ℕ) (hn : 4 ≤ n) : 16 * n ^ 2 ≤ 4 * n ^ 3 := by
  have h : 0 < n := by omega
  nlinarith [sq_nonneg (n : ℤ)]

/-- Sqrt sum upper bound cardinality. -/
theorem sqrt_sum_le_card {p : ℕ} (s : Fin p → ℝ) (_h0 : ∀ u, 0 ≤ s u)
    (h1 : ∀ u, s u ≤ 1) : ∑ u, Real.sqrt (s u) ≤ (p : ℝ) := by
  calc ∑ u, Real.sqrt (s u) ≤ ∑ _u : Fin p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        calc Real.sqrt (s u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (h1 u)
          _ = 1 := Real.sqrt_one
    _ = (p : ℝ) := by simp

/-- Peak upper bound. -/
theorem peak_le {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) (s : Fin p → ℝ)
    (h0 : ∀ u, 0 ≤ s u) (h1 : ∀ u, s u ≤ 1) :
    (∑ u, Real.sqrt (s u)) ^ 2 / ((p : ℝ) * (Q : ℝ)) ≤ (p : ℝ) / (Q : ℝ) := by
  have hsum : ∑ u, Real.sqrt (s u) ≤ (p : ℝ) := sqrt_sum_le_card s h0 h1
  have hnn : (0 : ℝ) ≤ ∑ u, Real.sqrt (s u) :=
    Finset.sum_nonneg (fun u _ => Real.sqrt_nonneg (s u))
  have hq : (0 : ℝ) < (p : ℝ) * (Q : ℝ) := by
    have h1' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have h2' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    exact mul_pos h1' h2'
  have hsq : (∑ u, Real.sqrt (s u)) ^ 2 ≤ ((p : ℝ)) ^ 2 := by nlinarith
  calc (∑ u, Real.sqrt (s u)) ^ 2 / ((p : ℝ) * (Q : ℝ))
      ≤ ((p : ℝ) ^ 2) / ((p : ℝ) * (Q : ℝ)) := by
        exact div_le_div_of_nonneg_right hsq (le_of_lt hq)
    _ = (p : ℝ) / (Q : ℝ) := by
        have hp' : (p : ℝ) ≠ 0 := by positivity
        field_simp

/-- Identity all one. -/
theorem eq_all_one {p : ℕ} (s : Fin p → ℝ) (h0 : ∀ u, 0 ≤ s u) (h1 : ∀ u, s u ≤ 1)
    (h : ∑ u, Real.sqrt (s u) = (p : ℝ)) : ∀ u, s u = 1 := by
  have hzero : ∑ u, (1 - Real.sqrt (s u)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [h]
  have hnn : ∀ u ∈ (Finset.univ : Finset (Fin p)), 0 ≤ 1 - Real.sqrt (s u) := by
    intro u _
    have hle : Real.sqrt (s u) ≤ 1 := by
      calc Real.sqrt (s u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (h1 u)
        _ = 1 := Real.sqrt_one
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  intro u
  have hu : Real.sqrt (s u) = 1 := by
    have := hall u (Finset.mem_univ u)
    linarith
  calc s u = (Real.sqrt (s u)) ^ 2 := (Real.sq_sqrt (h0 u)).symm
    _ = 1 := by rw [hu]; norm_num

/-- All one imp identity. -/
theorem all_one_imp_eq {p : ℕ} (s : Fin p → ℝ) (h : ∀ u, s u = 1) :
    ∑ u, Real.sqrt (s u) = (p : ℝ) := by
  simp [h]

/-- Peak coherent identity. -/
theorem peak_coherent_eq {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    ((p : ℝ) ^ 2) / ((p : ℝ) * (Q : ℝ)) = (p : ℝ) / (Q : ℝ) := by
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  field_simp

/-- Peak incoherent identity. -/
theorem peak_incoherent_eq {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    (p : ℝ) / ((p : ℝ) * (Q : ℝ)) = 1 / (Q : ℝ) := by
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  field_simp

/-- Gain ratio. -/
theorem gain_ratio {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    ((p : ℝ) / (Q : ℝ)) / (1 / (Q : ℝ)) = (p : ℝ) := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  field_simp

/-- Coherent lower bound incoherent. -/
theorem coherent_ge_incoherent {p Q : ℕ} (hp : 1 ≤ p) (hQ : 0 < Q) :
    1 / (Q : ℝ) ≤ (p : ℝ) / (Q : ℝ) := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ (le_of_lt hQ')
  linarith

end Qatlib.Concepts.SemidirectHSP.ReversibleWriteback
