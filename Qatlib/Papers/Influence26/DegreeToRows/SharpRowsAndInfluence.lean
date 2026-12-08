/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.DegreeToRows.SharpSensitivity
public import Qatlib.Papers.Influence26.InfluenceBound.Main
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PrintedAA
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PrintedRow

/-!
# Sharp fractional rows and the constants of the influence theorem

[Turturean2026], Remarks 6.9 and 8.4. The real fractional packing is rounded on lists
of `M²` slots per coordinate. The sharper sensitivity bound on the disjointification
gadget halves the signed row cost. Using both sharpenings increases the coefficient in
the influence lower bound by a factor of eight.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.InfluenceBound.SharpSensitivity
open Finset
noncomputable section

/-- Twice the full-increment packing objective lies below `π² d²`, uniformly at every vertex. -/
theorem sharp_packing {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (f : Cube ι → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hd : HasDegreeLE f d) (x : Cube ι)
    (κ : Finset ι → ℝ) (hκ : ∀ S, 0≤κ S)
    (hpack : ∀ i, ∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), κ S ≤ 1) :
    (∑ S, κ S*|f x-f (flipSet x S)|) ≤ Real.pi^2*(d:ℝ)^2/2 := by
  classical
  let v (S : Finset ι) := |f x-f (flipSet x S)|
  have key := Pack.le_of_scaled (2*∑ S, κ S*v S) (2*∑ S, v S) d (by
    intro M hM
    let k (S : Finset ι) := ⌊((M^2 : ℕ):ℝ)*κ S⌋₊
    let m := ⌈Real.pi*(M:ℝ)/2⌉₊
    have hblock := sharp_block d f hf hd x (Σ S : Finset ι, Fin (k S))
      (fun b => b.1) (M^2) m (Pack.gate_pos M hM) (Pack.card_blocks_le κ hκ hpack (M^2))
      (Pack.gate_cos M hM)
    change (∑ b : (Σ S : Finset ι, Fin (k S)), v b.1) ≤ 2*(d:ℝ)^2*(m:ℝ)^2 at hblock
    rw [Pack.sum_blocks] at hblock
    have hround (S : Finset ι) : (M:ℝ)^2*(κ S*v S) ≤ (k S:ℝ)*v S+v S := by
      have hfloor := Nat.lt_floor_add_one (((M^2:ℕ):ℝ)*κ S)
      change ((M^2:ℕ):ℝ)*κ S < (k S:ℝ)+1 at hfloor
      push_cast at hfloor
      have h := mul_le_mul_of_nonneg_right hfloor.le (show 0≤v S from abs_nonneg _)
      linarith only [h]
    have hsum := Finset.sum_le_sum (s:=univ) (fun S _ => hround S)
    rw [←mul_sum,sum_add_distrib] at hsum
    have hgate : 4*(m:ℝ)^2 ≤ (Real.pi*(M:ℝ)+2)^2 := Pack.gate_sq M
    have hmul := mul_le_mul_of_nonneg_left hgate (sq_nonneg (d:ℝ))
    linarith only [hsum,hblock,hmul])
  change (∑ S, κ S*v S) ≤ _
  linarith only [key]

/-- The original pointwise row bound on the sign cube, with cost `π² d²/2`. -/
theorem sharp_rows {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (f : Cube ι → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hd : HasDegreeLE f d) :
    ∃ a : Cube ι → ι → ℝ, (∀ x i, 0 ≤ a x i) ∧
      (∀ x, ∑ i, a x i ≤ Real.pi^2*(d:ℝ)^2/2) ∧
      ∀ x y, |f x-f y| ≤ ∑ i ∈ diffSet x y, a x i := by
  have h (x : Cube ι) := coverDuality ι (fun S => |f x-f (flipSet x S)|)
    (Real.pi^2*(d:ℝ)^2/2) (by positivity)
    (by rw [flipSet_empty,sub_self,abs_zero]) (sharp_packing d f hf hd x)
  choose a hnn hcost hcov using h
  refine ⟨a,hnn,hcost,fun x y => ?_⟩
  simpa only [flipSet_diffSet] using hcov x (diffSet x y)

/-- Agarwal–Ben-David Theorem 1.7, with the `π² d²/4` cost after the zero-one affine change. -/
theorem zero_one_rows : RowBound := by
  intro ι _ _ d f hr hd
  let g (x : Cube ι) := -1+2*f x
  have hg : HasDegreeLE g d := Row.hasDegreeLE_add (Row.hasDegreeLE_const (-1) d)
    (Row.hasDegreeLE_const_mul 2 hd)
  have hrg (x) : |g x|≤1 := abs_le.mpr ⟨by dsimp [g]; linarith [(hr x).1],
    by dsimp [g]; linarith [(hr x).2]⟩
  obtain ⟨a,_,hc,hcov⟩ := sharp_rows d g hrg hg
  refine ⟨fun x i => a x i / 2,fun x y => ?_,fun x => ?_⟩
  · have h := hcov x y
    have hgxy : g x-g y = 2*(f x-f y) := by dsimp [g]; ring
    rw [hgxy,abs_mul,abs_two] at h
    rw [←Finset.sum_div]
    linarith
  · rw [←Finset.sum_div]
    linarith [hc x]

/-- The fixed paper's printed independent-theorem interface has an unconditional instance. -/
theorem printed_fractional_rows : Bridge.FbsDegPrinted :=
  Bridge.printed_of_rowBound zero_one_rows

/-- The stronger fractional row premise in the author's conditional interface is itself
realized by the sharp packing construction. -/
theorem fractional_rows_for_bounded_polynomials : FbsDegreeBound := printed_fractional_rows

/-- The fourfold improved Boolean threshold follows without any additional row premise. -/
theorem improved_boolean_influence : ExplicitBoundImproved :=
  aaronson_ambainis_of_fbsDegreeBound fractional_rows_for_bounded_polynomials

/-- Applying only the row improvement gives the stated factor-four coefficient. -/
theorem row_improved_influence : MainTheoremImproved :=
  mainTheoremImproved_of_rowBound zero_one_rows

/-- Applying only the pointwise-increment improvement doubles the original coefficient. -/
theorem increments_improved_influence : Bridge.MainBound (12500*Real.pi^8) := by
  intro ι _ _ d f hb hd hv
  obtain ⟨a,hnn,hc,hcov⟩ := rowBoundPM ι d f hb hd
  obtain ⟨i,hi⟩ := Average.influence_of_incr influenceBound f a hnn hc hcov
    (pointwise d f hb hd) hv
  exact ⟨i,hi.trans_eq (by ring)⟩

/-- Using the two sharper inputs together gives the eightfold coefficient in the sign model. -/
theorem jointly_improved_influence : Bridge.MainBound (3125/4*Real.pi^8) := by
  intro ι _ _ d f hb hd hv
  obtain ⟨a,hnn,hc,hcov⟩ := sharp_rows d f hb hd
  obtain ⟨i,hi⟩ := Average.influence_of_incr influenceBound f a hnn hc hcov
    (pointwise d f hb hd) hv
  exact ⟨i,hi.trans_eq (by ring)⟩

/-- Both improvements in the first Aaronson–Ambainis estimate for an actual zero-one cube
polynomial, with the printed coefficient `64 √15/(125 π⁴)`. -/
theorem jointly_improved_zero_one (N d : ℕ) (p : MvPolynomial (Fin N) ℝ)
    (hp : p.totalDegree ≤ d) (hrange : ∀ X, 0 ≤ Bridge.ev01 p X ∧ Bridge.ev01 p X ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hv : Bridge.Ex (fun X => (Bridge.ev01 p X-Bridge.Ex (Bridge.ev01 p))^2) ≥ ε) :
    ∃ i, Bridge.Ex (fun X => (Bridge.ev01 p X-Bridge.ev01 p (Bridge.flipBit X i))^2) ≥
      64*Real.sqrt 15/(125*Real.pi^4)*(ε^2*Real.sqrt ε)/(d:ℝ)^6 := by
  obtain ⟨i,hi⟩ := Bridge.zo_of_mainBound jointly_improved_influence N d p hp hrange ε hε hv
  have hD : (0:ℝ)<d := lt_of_lt_of_le one_pos (Bridge.zo_hyps_force N d p hp hrange ε hε hv).1
  exact ⟨i,(Bridge.sqrt_form_iff (c₁:=64) (c₂:=125) (k:=3072) (m:=3125/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε.le hD
    (Bridge.Ex_nonneg fun X => sq_nonneg _)).mpr hi⟩

end
end Qatlib.Papers.Influence26.InfluenceBound.SharpSensitivity
