/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Expansion
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Packing
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From a packed integer to positivity on the closed chart

Every index has a unique slot. Collecting equal powers commutes with
integer and real evaluation. Strict positivity survives at endpoints
because a nonzero pair supports at least one corner monomial.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

open Finset

/-- The multidegree of the determinant after clearing all denominators. -/
abbrev top : Degree := ⟨36,8,6⟩

/-- Recovery of each valid exponent triple from a bounded slot number. -/
theorem slot_spec {i : Degree} (h : Within i top) : slot i < 2331 ∧ unpack (slot i) = i := by
  rcases i with ⟨x,y,z⟩
  simp only [Within,slot,unpack,Degree.mk.injEq] at h ⊢
  omega

private def corner (x : ℝ) (n : ℕ) := if 0 < x then 0 else n

private theorem corner_spec (n : ℕ) {x y : ℝ} (h : 0 ≤ x ∧ 0 ≤ y ∧ 0 < x+y) :
    corner x n ≤ n ∧ 0 < x^(n-corner x n) * y^corner x n := by
  unfold corner
  split
  · rename_i hx
    simp only [tsub_zero,pow_zero,mul_one]
    exact ⟨Nat.zero_le _,pow_pos hx _⟩
  · rename_i hx
    have hy : 0 < y := h.2.2.trans_le (add_le_of_nonpos_left (le_of_not_gt hx))
    simp only [tsub_self,pow_zero,one_mul]
    exact ⟨le_refl _,pow_pos hy _⟩

private theorem active {p : Coordinates} (hp : Admissible p) :
    ∃ k < 2331, 0 < mono p top (unpack k) := by
  obtain ⟨hx,hx'⟩ := corner_spec 36 hp.1
  obtain ⟨hy,hy'⟩ := corner_spec 8 hp.2.1
  obtain ⟨hz,hz'⟩ := corner_spec 6 hp.2.2
  let j : Degree := ⟨corner p.x₀ 36,corner p.y₀ 8,corner p.z₀ 6⟩
  obtain ⟨h,hj⟩ := slot_spec (i := j) ⟨hx,hy,hz⟩
  exact ⟨slot j,h,hj.symm ▸ (show 0 < mono p top j from mul_pos (mul_pos hx' hy') hz')⟩

private theorem mono_nonneg {p : Coordinates} (hp : Admissible p) (i : Degree) :
    0 ≤ mono p top i := by
  obtain ⟨⟨h₁,h₂,_⟩,⟨h₃,h₄,_⟩,h₅,h₆,_⟩ := hp
  unfold mono
  positivity

variable {T : Type} [Fintype T]

/-- Sum of the signed integer coefficients assigned to a given slot. -/
def coefficient (c : T → ℤ) (i : T → Degree) (k : ℕ) :=
  ∑ j, if slot (i j) = k then c j else 0

/-- The uncollected mass bounds every collected coefficient. -/
theorem coefficient_le (c : T → ℤ) (i : T → Degree) (k : ℕ) :
    |coefficient c i k| ≤ ∑ j, |c j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

/-- Collected evaluation agrees with the original sum for any slot weights. -/
theorem collect {R : Type} [CommRing R] (c : T → ℤ) (i : T → Degree)
    (hi : ∀ j, Within (i j) top) (w : ℕ → R) :
    ∑ j, (c j : R) * w (slot (i j)) =
      ∑ k ∈ range 2331, (coefficient c i k : R) * w k := by
  simp only [coefficient,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := range 2331)]
  apply sum_congr rfl
  intro j _
  simp [apply_ite (Int.cast : ℤ → R),ite_mul,(slot_spec (hi j)).1]

/-- The two executable checks are a bound on the digit size and a bit mask. -/
def accepts (d : ℕ) (f : Form top) : Bool :=
  decide (f.mass < (2:ℤ)^d) && flags d 2331 (f.packed (2^(d+1)))

/-- Soundness of the integer check on every nonnegative projective point. -/
theorem positive_of_accepts (d : ℕ) (f : Form top) (hf : accepts d f = true)
    {p : Coordinates} (hp : Admissible p) : 0 < f.value p := by
  obtain ⟨T,inst,c,i,hi,hm,hb,hx⟩ := represent p (2^(d+1)) f
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,hm,hb] at hf
  have hh := collect c i hi (fun k => ((2:ℤ)^(d+1))^k)
  push_cast at hf
  simp only [Int.cast_id] at hh
  have hpos := positive_digits d 2331 (coefficient c i)
    (fun k _ => (coefficient_le c i k).trans_lt hf.1)
    (by rw [← hh]; exact hf.2)
  have hr := collect c i hi (fun k => mono p top (unpack k))
  have hdec (j : T) : unpack (slot (i j)) = i j := (slot_spec (hi j)).2
  simp only [hdec] at hr
  rw [hx,hr]
  obtain ⟨k,hk,ht⟩ := active hp
  refine sum_pos' (fun j hj => mul_nonneg ?_ (mono_nonneg hp _))
    ⟨k,mem_range.mpr hk,mul_pos ?_ ht⟩
  · exact_mod_cast (hpos _ (mem_range.mp hj)).le
  · exact_mod_cast hpos _ hk

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
