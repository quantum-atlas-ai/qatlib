/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryOutput
public import Qatlib.Papers.AdiabEquiv04.MainResults.PhysicalPathBounds

@[expose] public section

/-!
# Cost of the physical run and padded circuit simulation

Definition 2.2 of [AharonovEtAl2007Adiabatic] defines cost as duration
times the maximum spectral norm on the physical path. The explicit
duration from Claim 3.9 and the rounded padding from Lemma 3.10 yield
a polynomial cost in the original length and inverse accuracy, when
each wire is used by an original gate as in the source's analysis.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- With the duration chosen for Claim 3.9 and only active wires, the
five-local history preparation has cost at most `36720 * L^7 / ε`. -/
theorem source_history_cost {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (hused : ∀ q : Fin n, ∃ l : Fin L, (gates l).i = q ∨ (gates l).j = q)
    (ε : ℝ) (hε : 0 < ε) :
    let T := 7344 * (L : ℝ) ^ 6 / ε
    T * sSup ((fun s : ℝ => ‖(sourcePath n L hL gates s).mat‖) '' Set.Icc 0 1) ≤
      36720 * (L : ℝ) ^ 7 / ε := by
  intro T
  have hT : 0 ≤ T := by dsimp [T]; positivity
  calc
    _ ≤ 5 * L * T := physical_path_cost_active n L hL gates hused T hT
    _ = _ := by dsimp [T]; ring

/-- The five-local simulation with identity padding produces the original
circuit output within the requested trace distance and takes time
polynomial in the original length and inverse capped accuracy.
The active-wire condition is the one used in Claim 3.9's cost analysis. -/
theorem source_padded_adiabatic_cost {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (hused : ∀ q : Fin n, ∃ l : Fin L, (gates l).i = q ∨ (gates l).j = q)
    (ε : ℝ) (hε : 0 < ε) :
    let e := min ε 1
    let M := ⌈2 * (L : ℝ) / e⌉₊
    let T := 7344 * (M : ℝ) ^ 6 / (e / 2)
    ∃ hM : 2 ≤ M,
      StateClose (partialTrace (ketDensity (sourceHistoryEvolution n M hM (padGates gates L) T)))
        (alpha gates L) ε ∧
      T * sSup ((fun s : ℝ => ‖(sourcePath n M hM (padGates gates L) s).mat‖) '' Set.Icc 0 1) ≤
        160613280 * (L : ℝ) ^ 7 / e ^ 8 := by
  intro e M T
  obtain ⟨hM, hRead⟩ := source_padded_adiabatic_readout hL gates ε hε
  refine ⟨hM, hRead, ?_⟩
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hdiv : (L : ℝ) ≤ 2 * (L : ℝ) / e := (le_div_iff₀ he).2 (by
    have h := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ (L : ℝ))
    linarith)
  have hLM : L ≤ M := by
    change L ≤ ⌈2 * (L : ℝ) / e⌉₊
    exact_mod_cast hdiv.trans (Nat.le_ceil (2 * (L : ℝ) / e))
  have hActive (q : Fin n) : ∃ l : Fin M,
      ((padGates gates L) l).i = q ∨ ((padGates gates L) l).j = q := by
    obtain ⟨l, hl⟩ := hused q
    exact ⟨⟨l, l.isLt.trans_le hLM⟩, by simpa only [padGates, ite_eq_left l.isLt] using hl⟩
  have hMbound : (M : ℝ) ≤ 3 * (L : ℝ) / e := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (L : ℝ) / e)).le
    have hOne : 1 ≤ (L : ℝ) / e := (le_div_iff₀ he).2 (by linarith)
    change (⌈2 * (L : ℝ) / e⌉₊ : ℝ) ≤ _
    linarith only [hc, hOne, show 2 * (L : ℝ) / e = 2 * ((L : ℝ) / e) by ring,
      show 3 * (L : ℝ) / e = 3 * ((L : ℝ) / e) by ring]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  calc
    _ ≤ 5 * M * T := physical_path_cost_active n M hM (padGates gates L) hActive T hT
    _ = 73440 * (M : ℝ) ^ 7 / e := by
      dsimp [T]
      field_simp [he.ne']
      ring
    _ ≤ 73440 * (3 * (L : ℝ) / e) ^ 7 / e :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMbound 7) (by norm_num)) he.le
    _ = _ := by
      field_simp [he.ne']
      norm_num

end Qatlib.Papers.AdiabEquiv04.MainResults
