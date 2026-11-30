/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QGradient17.GradientAlgo.AnalyticGrid.SourceAnalyticGrid
public import Qatlib.Papers.QGradient17.GradientAlgo.SourcePipeline.SourceTheorem21

@[expose] public section

/-!
# Analytic central differences and gradient readout

The proof of [GilyenArunachalamWiebe2019], Theorem 25, feeds the geometric
central-difference tail of Theorem 24 into the finite-grid readout of
Theorem 21. We use an explicit dyadic choice of radius and order, and perform
that composition for the exact central-difference phase. This gives the
gradient guarantee and the counts in the central-difference oracle model.

## References

* [Gilyén, Arunachalam, and Wiebe, 2019][GilyenArunachalamWiebe2019]
-/

namespace Qatlib.Papers.QGradient17

open Qatlib.Concepts.GradientOracle.CentralDiff
open Qatlib.Concepts.GradientOracle.GradientAlgo
open Qatlib.Concepts.GradientOracle.ReadoutTools
open Qatlib.Concepts.SignalPrimitive.GridGradient
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Papers.QGradient17.GradientAlgo.AnalyticGrid
open Qatlib.Papers.QGradient17.GradientAlgo.SourcePipeline
open scoped Classical

/-- The central-difference order is the base-two ceiling logarithm of the
required tail scale, with minimum one. -/
noncomputable def analyticDifferenceOrder (d : ℕ) (c ε : ℝ) : ℕ :=
  max 1 (Nat.clog 2 ⌈5376 * Real.pi * c * Real.sqrt d / ε⌉₊)

/-- The radius makes the geometric ratio of the analytic tail exactly one half. -/
noncomputable def analyticGradientRadius (d : ℕ) (c ε : ℝ) : ℝ :=
  1 / (16 * c * (analyticDifferenceOrder d c ε : ℝ) * Real.sqrt d)

/-- The chosen grid radius is positive, the tail ratio equals one half, and the
tail error is within the allowance of Theorem 21. -/
theorem analytic_gradient_parameters {d : ℕ} (hd : 0 < d) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    let m := analyticDifferenceOrder d c ε
    let r := analyticGradientRadius d c ε
    0 < m ∧ 0 < r ∧
      8 * r * c * (m : ℝ) * Real.sqrt d = 1 / 2 ∧
      (8 * r * c * (m : ℝ) * Real.sqrt d) ^ (2 * m + 1) /
        (1 - 8 * r * c * (m : ℝ) * Real.sqrt d) ≤ ε * r / (8 * 42 * Real.pi) := by
  let m := analyticDifferenceOrder d c ε
  let r := analyticGradientRadius d c ε
  let a : ℝ := 16 * c * Real.sqrt d
  let b : ℝ := 8 * 42 * Real.pi
  let q : ℝ := 5376 * Real.pi * c * Real.sqrt d / ε
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hrDef : r = 1 / (a * m) := by
    dsimp [r, analyticGradientRadius, a, m]
    ring
  have hr : 0 < r := by rw [hrDef]; positivity
  have hhalf : 8 * r * c * (m : ℝ) * Real.sqrt d = 1 / 2 := by
    rw [hrDef]
    dsimp [a]
    field_simp
    ring
  refine ⟨hm, hr, hhalf, ?_⟩
  rw [hhalf]
  have hqnat : ⌈q⌉₊ ≤ 2 ^ m := by
    exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
      (le_max_right 1 (Nat.clog 2 ⌈q⌉₊)))
  have hq : q ≤ (2 : ℝ) ^ m :=
    (Nat.le_ceil q).trans (by exact_mod_cast hqnat)
  have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hpow : q * m ≤ (2 : ℝ) ^ (2 * m) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hq hm2 hm'.le (by positivity)
  have hprod : a * b * m ≤ ε * (2 : ℝ) ^ (2 * m) := by
    have hqEq : q * m = (a * b * m) / ε := by dsimp [q, a, b]; ring
    rw [hqEq] at hpow
    linarith only [(div_le_iff₀ hε).mp hpow]
  have htail : (1 / 2 : ℝ) ^ (2 * m + 1) / (1 - 1 / 2) = 1 / (2 : ℝ) ^ (2 * m) := by
    rw [pow_succ, one_div_pow]
    ring
  rw [htail]
  change 1 / (2 : ℝ) ^ (2 * m) ≤ ε * r / b
  rw [hrDef]
  rw [show ε * (1 / (a * m)) / b = ε / (a * b * m) by ring]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hprod)

/-- The symmetric analytic grid agrees with the scaled grid used by the readout. -/
private theorem analytic_grid_center_eq (n : ℕ) (r : ℝ) (z : Fin (2 ^ n)) :
    gridCenter (2 ^ n) r z = r * sourceGradientGridPoint n z := by
  unfold gridCenter sourceGradientGridPoint
  push_cast
  congr 1
  field_simp
  ring

/-- An analytic function with the derivative bound of [GilyenArunachalamWiebe2019],
Theorem 25, at the origin admits the full-vector readout on the chosen central-difference
grid. The first-derivative bound supplies the range parameter. The query count refers
to the exact central-difference phase before its synthesis from the original oracle. -/
theorem analytic_gradient_readout
    (d : ℕ) (hd : 0 < d) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (δ : ℚ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : AnalyticOnNhd ℝ f Set.univ)
    (hb : ∀ (k : ℕ) (α : Fin k → Fin d),
      |iteratedFDeriv ℝ k f 0
          (fun i : Fin k => EuclideanSpace.single (α i) (1 : ℝ))|
        ≤ c ^ k * (k : ℝ) ^ ((k : ℝ) / 2)) :
    let m := analyticDifferenceOrder d c ε
    let r := analyticGradientRadius d c ε
    let g := fun j : Fin d => (fderiv ℝ f 0) (EuclideanSpace.single j (1 : ℝ))
    let nε : ℤ := ⌈Real.logb 2 (4 / (r * ε))⌉
    let nL : ℤ := ⌈Real.logb 2 (3 * r * (c + ε))⌉
    let n : ℕ := (nε + nL).toNat
    let k := gradientMedianRepetitions d δ
    let φ := fun z : GradientGrid d (2 ^ n) =>
      (2 : ℝ) ^ nε * centralDiffApply m f (gridPoint d (2 ^ n) r z)
    1 - (δ : ℝ) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * k + 1) → GradientGrid d (2 ^ n) =>
          ∀ j, |((2 : ℝ) ^ nL / r) * ((gradientMedianCounted k ω j).1 : ℝ) - g j| ≤ ε),
          gradientFreshMass d (2 ^ n) (Nat.pow_pos (by decide)) φ ω ∧
      freshDataQueries (gradientFreshWord d (2 ^ n) (2 * k + 1)) = 2 * k + 1 ∧
      freshInputQueries (gradientFreshWord d (2 ^ n) (2 * k + 1)) = 0 ∧
      freshFixedGates (gradientFreshWord d (2 ^ n) (2 * k + 1)) = 2 * d * (2 * k + 1) := by
  dsimp only
  let m := analyticDifferenceOrder d c ε
  let r := analyticGradientRadius d c ε
  let L := c + ε
  let g := fun j : Fin d => (fderiv ℝ f 0) (EuclideanSpace.single j (1 : ℝ))
  let nε : ℤ := ⌈Real.logb 2 (4 / (r * ε))⌉
  let nL : ℤ := ⌈Real.logb 2 (3 * r * L)⌉
  let n : ℕ := (nε + nL).toNat
  let t : ℝ := 8 * r * c * (m : ℝ) * Real.sqrt d
  let err : ℝ := t ^ (2 * m + 1) / (1 - t)
  let table := fun z : GradientGrid d (2 ^ n) => centralDiffApply m f (gridPoint d (2 ^ n) r z)
  let S : Finset (GradientGrid d (2 ^ n)) := Finset.univ.filter fun z =>
    |∑ j, g j * gridCenter (2 ^ n) r (z j) - table z| ≤ err
  have hg (j : Fin d) : |g j| ≤ L := by
    have hj := hb 1 (fun _ => j)
    simp only [iteratedFDeriv_one_apply, pow_one, Nat.cast_one, Real.one_rpow] at hj
    exact hj.trans (by dsimp [L]; linarith)
  obtain ⟨hm, hr, ht, herr⟩ := analytic_gradient_parameters hd hc hε
  have ht1 : t < 1 := by change 8 * r * c * (m : ℝ) * Real.sqrt d < 1; rw [ht]; norm_num
  have hbad : ((Finset.univ \ S).card : ℝ) ≤ ((2 : ℝ) ^ n) ^ d / 1000 := by
    have hs : Finset.univ \ S = Finset.univ.filter (fun z : GradientGrid d (2 ^ n) =>
      err < |∑ j, g j * gridCenter (2 ^ n) r (z j) - table z|) := by
      ext z
      simp [S, not_le]
    rw [hs]
    exact_mod_cast source_theorem_twentyfour d m hm r c hr hc f hf hb (2 ^ n) ht1
  have hgood (z : GradientGrid d (2 ^ n)) (hz : z ∈ S) :
      |table z - (0 + ∑ j, g j * (r * sourceGradientGridPoint n (z j)))| ≤
        ε * r / (8 * 42 * Real.pi) := by
    have hh := (Finset.mem_filter.mp hz).2.trans herr
    rw [zero_add, abs_sub_comm]
    simpa only [analytic_grid_center_eq] using hh
  obtain ⟨_, hs, hq, hi, hfCount, _⟩ := source_theorem_twentyone d 0 r ε L δ g
    hr hε (by dsimp [L]; linarith) hδ hδ1 hg table S hbad hgood
  exact ⟨hs, hq, hi, hfCount⟩

end Qatlib.Papers.QGradient17
