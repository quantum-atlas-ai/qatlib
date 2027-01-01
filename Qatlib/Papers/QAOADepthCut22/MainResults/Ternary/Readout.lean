/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Comparison

@[expose] public section

/-!
# A scalar interval for the limiting cut coefficient

The signed sum of products gives a direct dyadic enclosure of Eq. (3.11).
This avoids the deliberately conservative uniform tolerance of the
earlier comparison lemma when a more precise point value is wanted.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message Hyper.Padding

namespace Ball

/-- Enclose a sum over the first n indices. -/
def total (f : ℕ → Ball) : ℕ → Ball
  | 0 => 0
  | n+1 => total f n + f n

theorem holds_total (f : ℕ → Ball) {n : ℕ} (g : Fin n → ℝ)
    (h : ∀ i, (f i.val).Holds (g i)) :
    (total f n).Holds (∑ i, g i) := by
  induction n with
  | zero => simpa [total] using holds_zero
  | succ n ih =>
    rw [total,Fin.sum_univ_castSucc]
    exact (ih (fun i => g i.castSucc) (fun i => h i.castSucc)).add (h (Fin.last n))

/-- Compare the outward interval to a pair of nonnegative rational bounds. -/
theorem Holds.bounds {x : Ball} {a : ℝ} (hx : x.Holds a) (l u d : ℕ) (hd : 0 < d)
    (hl : (x.n+x.r)*d+l*unit ≤ x.p*d)
    (hu : (x.p+x.r)*d ≤ x.n*d+u*unit) :
    (l:ℝ)/d ≤ a ∧ a ≤ (u:ℝ)/d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl' : ((x.n:ℝ)+x.r)*d+l*unit ≤ (x.p:ℝ)*d := by exact_mod_cast hl
  have hu' : ((x.p:ℝ)+x.r)*d ≤ (x.n:ℝ)*d+u*unit := by exact_mod_cast hu
  rw [Holds,center,abs_le] at hx
  have h₁ := mul_le_mul_of_nonneg_right hx.1 hd'.le
  have h₂ := mul_le_mul_of_nonneg_right hx.2 hd'.le
  rw [div_le_iff₀ hd',le_div_iff₀ hd']
  constructor <;> apply le_of_mul_le_mul_left _ unit_real_pos <;>
    linarith only [h₁,h₂,hl',hu']

end Ball

namespace Table

/-- Dyadic evaluation of the signed real readout for a given prefix. -/
def scalar (T : Table) (p : ℕ) :=
  Ball.total (fun i =>
    -(((T.value p i).1 * (T.value p i).2 * T.gamma i).times 2)) p

/-- A complete replay encloses the value at the exact real angles. -/
theorem scalar_holds {p : ℕ} {T : Table} (β γ : Fin p → ℝ)
    (ha : T.Angles (Input.physical β γ) p)
    (checks : ∀ t < p, T.Valid t ∧ T.Replays t (T.root t)) :
    (T.scalar p).Holds (nuPInf β γ).re := by
  rw [estimate_eq,estimate]
  apply Ball.holds_total
  intro i
  rw [center_eq]
  have h := enclose β γ ha checks i
  have hg : (T.gamma i).Holds (γ i) := by
    simpa only [Input.physical,dite_eq_left i.isLt] using (ha i i.isLt).2
  have hq := (((h.1.mul h.2).mul hg).times 2).neg
  rw [Nat.cast_ofNat] at hq
  convert hq using 1
  ring

end Table

namespace Printed

/-- At the displayed four-place inputs the limiting coefficient lies
between the following consecutive multiples of 10⁻²¹. -/
theorem scalar_interval (checks : ∀ t < 11, table.Valid t ∧ table.Replays t (table.root t)) :
    640799902227099789324/1000000000000000000000 ≤ (nuPInf tableBeta tableGamma).re ∧
    (nuPInf tableBeta tableGamma).re ≤ 640799902227099789325/1000000000000000000000 := by
  have hs := (Table.scalar_holds tableBeta tableGamma angles checks).bounds
    640799902227099789324 640799902227099789325 1000000000000000000000
    (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using hs

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
