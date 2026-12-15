/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.SharpMarkovHelpers
public import Qatlib.Papers.Influence26.InfluenceBound.Row.Sensitivity
public import Qatlib.Papers.Influence26.InfluenceBound.Row.Block

/-!
# A sharp mixed-direction derivative bound on a corner of the cube

[Turturean2026], Remarks 6.9 and 8.4, cite Filmus, Hatami, Keller and Lifshitz for the
factor two improvement in pointwise sensitivity. The proof below uses the two circle
identities `a²+b²=t²+v²=1`. In each coordinate `at±bv` stays inside the interval.
Two sharp scalar endpoint estimates extract the mixed directional derivative.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.InfluenceBound.SharpSensitivity
open Finset Polynomial
open Qatlib.Concepts.QueryComplexity.DegreeMethod
noncomputable section

/-- If `sqrt(1-t²) R(t)` is bounded by M and `deg R < d`, then `|R(1)| ≤ d M`.
The polynomial `M²−2(1−X²)R²` reaches its range endpoint at one. -/
theorem weighted_endpoint {d : ℕ} (R : ℝ[X]) (hd : R.natDegree < d)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (1-t^2)*(R.eval t)^2 ≤ M^2) :
    |R.eval 1| ≤ (d : ℝ)*M := by
  let p : ℝ[X] := C (M^2) - C 2 * ((1-X^2) * R^2)
  have hq : (1-X^2 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hR : (R^2).natDegree ≤ 2*R.natDegree := natDegree_pow_le
  have hprod : ((1-X^2)*R^2 : ℝ[X]).natDegree ≤ 2*d :=
    natDegree_mul_le.trans (by omega)
  have hp : p.natDegree ≤ 2*d := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans hprod)
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |p.eval t| ≤ M^2 := by
    have ht' : 0 ≤ 1-t^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    simp only [p, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C]
    exact abs_le.mpr ⟨by linarith [hb t ht], by linarith [mul_nonneg ht' (sq_nonneg (R.eval t))]⟩
  have h := sharp_markov_endpoint_right hp (sq_nonneg M) hbound
  have he : p.derivative.eval 1 = 4 * (R.eval 1)^2 := by
    simp [p, derivative_mul, derivative_pow, derivative_sub]; ring
  rw [he, abs_of_nonneg (by positivity)] at h
  push_cast at h
  have hsq : |R.eval 1| ^ 2 ≤ ((d:ℝ)*M)^2 := by
    rw [sq_abs]
    nlinarith only [h]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM)).mp hsq

/-- The product on a circle splits into an even polynomial and `v` times an odd polynomial.
At `t=1` the odd coefficient sums the signed coordinate derivatives of the monomial. -/
private theorem monomial_circle {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ℝ) (σ : ι → ℝ) :
    ∃ E O : ℝ[X], E.natDegree ≤ S.card ∧ (O=0 ∨ O.natDegree < S.card) ∧
      (∀ t v : ℝ, t^2+v^2=1 →
        E.eval t + v*O.eval t = ∏ i ∈ S, (a*t+σ i*b*v)) ∧
      E.eval 1 = a^S.card ∧ O.eval 1 = b*a^(S.card-1)*∑ i ∈ S, σ i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,by simp,Or.inl rfl,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨E,O,hE,hO,hval,hE1,hO1⟩ := ih
    let e : ℝ[X] := C a * (X*E) + C (σ i*b) * ((1-X^2)*O)
    let o : ℝ[X] := C (σ i*b)*E + C a*(X*O)
    have hXe : (X*E).natDegree ≤ 1+S.card := natDegree_mul_le.trans (by simpa using Nat.add_le_add_left hE 1)
    have hq : (1-X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
    have hqo : ((1-X^2)*O).natDegree ≤ 1+S.card := by
      rcases hO with rfl | h
      · simp
      · exact natDegree_mul_le.trans (by omega)
    have hXo : (X*O).natDegree ≤ S.card := by
      rcases hO with rfl | h
      · simp
      · exact natDegree_mul_le.trans (by simpa using (show 1+O.natDegree ≤ S.card by omega))
    refine ⟨e,o,?_,Or.inr ?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_C_mul_le _ _).trans (by omega)))
    · rw [card_insert_of_notMem hi]
      have h : o.natDegree ≤ S.card :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hE)
          ((natDegree_C_mul_le _ _).trans hXo))
      omega
    · intro t v hv
      rw [prod_insert hi, ←hval t v hv]
      simp only [e,o,eval_add,eval_mul,eval_C,eval_sub,eval_one,eval_X,eval_pow]
      rw [show 1-t^2=v^2 by linarith]
      ring
    · simp [e,hE1,card_insert_of_notMem hi,pow_succ]; ring
    · rw [card_insert_of_notMem hi, sum_insert hi]
      simp only [o,eval_add,eval_mul,eval_X,eval_C,one_mul,hE1,hO1,Nat.add_sub_cancel]
      rcases S.eq_empty_or_nonempty with rfl | h
      · simp [mul_comm]
      · have he : a^S.card = a*a^(S.card-1) := by
          conv_lhs => rw [←Nat.sub_add_cancel h.card_pos, pow_succ]
          ring
        rw [he]
        ring

/-- On two unit circles, every coordinate of the substitution has absolute value at most one. -/
private theorem coordinate_bound {a b t v s : ℝ} (hab : a^2+b^2=1) (htv : t^2+v^2=1)
    (hs : s^2=1) : |a*t+s*b*v| ≤ 1 := by
  have hh : (a*t+s*b*v)^2+(a*v-s*b*t)^2 = (a^2+s^2*b^2)*(t^2+v^2) := by ring
  rw [hs,one_mul,hab,htv] at hh
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg (a*v-s*b*t)])

/-- A bounded multilinear polynomial on the solid cube has signed directional derivative
at the all-positive corner of magnitude at most `d²`. -/
theorem signed_corner {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Finset ι → ℝ) (d : ℕ)
    (hd : ∀ S, d < S.card → c S = 0)
    (hb : ∀ z : Cube ι, |∑ S, c S * chi S z| ≤ 1)
    (σ : ι → ℝ) (hσ : ∀ i, (σ i)^2=1) :
    |∑ S : Finset ι, c S * ∑ i ∈ S, σ i| ≤ (d:ℝ)^2 := by
  classical
  by_cases hD : d = 0
  · subst d
    have ht (S : Finset ι) : c S*(∑ i ∈ S, σ i)=0 := by
      rcases S.eq_empty_or_nonempty with rfl|h
      · simp
      · simp [hd S h.card_pos]
    simp [ht]
  have hpos : 0<d := Nat.pos_of_ne_zero hD
  let P : ℝ[X] := ∑ S : Finset ι, C (c S * ∑ i ∈ S, σ i) * X^(S.card-1)
  have hP : P.natDegree < d := by
    apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := d-1) _ _ ?_) (by omega)
    intro S _
    by_cases hs : S.card ≤ d
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
    · simp [hd S (lt_of_not_ge hs)]
  have hinner (a b : ℝ) (hab : a^2+b^2=1) : |b*P.eval a| ≤ (d:ℝ) := by
    choose E O hE hO hv he ho using (fun S : Finset ι => monomial_circle S a b σ)
    let R : ℝ[X] := ∑ S : Finset ι, C (c S) * O S
    have hR : R.natDegree < d := by
      apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := d-1) _ _ ?_) (by omega)
      intro S _
      by_cases hs : S.card ≤ d
      · rcases hO S with hz | hh
        · simp [hz]
        · exact (natDegree_C_mul_le _ _).trans (by omega)
      · simp [hd S (lt_of_not_ge hs)]
    have htest (t v : ℝ) (htv : t^2+v^2=1) :
        |(∑ S, c S*(E S).eval t) + v*R.eval t| ≤ 1 := by
      have h := Row.abs_multilinear_le_one c hb (fun i => a*t + σ i*b*v)
        (fun i => coordinate_bound hab htv (hσ i))
      have eqn : (∑ S, c S*(E S).eval t) + v*R.eval t =
          ∑ S, c S*∏ i ∈ S, (a*t + σ i*b*v) := by
        simp only [R,eval_finsetSum,eval_mul,eval_C,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro S _
        rw [←hv S t v htv]
        ring
      rwa [eqn]
    have heR := weighted_endpoint R hR (M:=1) zero_le_one (by
      intro t ht
      have hn : 0 ≤ 1-t^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
      let v := Real.sqrt (1-t^2)
      have hv2 : v^2=1-t^2 := Real.sq_sqrt hn
      have hp := abs_le.mp (htest t v (by linarith))
      have hm := abs_le.mp (htest t (-v) (by nlinarith))
      have hvb : |v*R.eval t| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1,hm.2],by linarith [hp.2,hm.1]⟩
      have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hvb
      simpa only [sq_abs,mul_pow,hv2] using hs)
    have hpR : R.eval 1 = b*P.eval a := by
      simp only [R,P,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro S _
      rw [ho]
      ring
    simpa only [hpR,mul_one] using heR
  have hout := weighted_endpoint P hP (Nat.cast_nonneg d) (by
    intro t ht
    have hn : 0 ≤ 1-t^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    have hs := (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg d)).mpr
      (hinner t (Real.sqrt (1-t^2)) (by linarith [Real.sq_sqrt hn]))
    simpa only [sq_abs,mul_pow,Real.sq_sqrt hn] using hs)
  simpa [P,eval_finsetSum,pow_two] using hout

/-- At the all-positive corner the full sum of absolute singleton changes is at most twice
the square of the degree, including mixed signs of those changes. -/
theorem corner_sensitivity {ι : Type} [Fintype ι] [DecidableEq ι] (G : Cube ι → ℝ)
    (d : ℕ) (hb : ∀ x, |G x| ≤ 1) (hd : HasDegreeLE G d) :
    ∑ j, |G (Row.zero ι)-G (Row.unit j)| ≤ 2*(d:ℝ)^2 := by
  classical
  obtain ⟨c,hc,hG⟩ := hd
  let Δ (j : ι) := G (Row.zero ι)-G (Row.unit j)
  let σ (j : ι) : ℝ := if 0 ≤ Δ j then 1 else -1
  have hσ (j : ι) : σ j ^ 2=1 := by dsimp [σ]; split <;> norm_num
  have hsign (j : ι) : |Δ j|=σ j*Δ j := by
    dsimp [σ]
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hΔ (j : ι) : σ j*Δ j = ∑ S : Finset ι, if j ∈ S then 2*c S*σ j else 0 := by
    dsimp [Δ]
    rw [hG, hG, ←sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro S _
    rw [Row.chi_zero,Row.chi_unit]
    by_cases hj : j ∈ S <;> simp [hj]; ring
  have he : (∑ j, |Δ j|) = 2*(∑ S : Finset ι, c S*∑ j ∈ S, σ j) := by
    simp only [hsign,hΔ]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro S _
    rw [Finset.sum_ite_mem, univ_inter, ←mul_sum, mul_assoc]
  change ∑ j, |Δ j| ≤ _
  rw [he]
  have h := signed_corner c d hc (fun z => by rw [←hG z]; exact hb z) σ hσ
  linarith [(abs_le.mp h).2]

/-- Applying the sharp sensitivity estimate to the paper's actual disjointification gadget
halves the bound for every admissible list of possibly overlapping blocks. -/
theorem sharp_block {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (f : Cube ι → ℝ) (hf : ∀ x, |f x| ≤ 1) (hd : HasDegreeLE f d) (x : Cube ι)
    (β : Type) [Fintype β] (S : β → Finset ι) (N m : ℕ) (hm : 0 < m)
    (hN : ∀ i, (univ.filter (fun b : β => i ∈ S b)).card ≤ N)
    (hNc : (N:ℝ)*(1-Real.cos (Real.pi/(m:ℝ))) ≤ 2) :
    ∑ b, |f x-f (flipSet x (S b))| ≤ 2*(d:ℝ)^2*(m:ℝ)^2 := by
  classical
  obtain ⟨a,ha,hfa⟩ := hd
  let c := 1-Real.cos (Real.pi/(m:ℝ))
  have hc : 0≤c := sub_nonneg.mpr (Real.cos_le_one _)
  have hbd (z : Cube ι) : |∑ T, a T*chi T z|≤1 := by rw [←hfa z]; exact hf z
  have hk := corner_sensitivity (Row.gadget a x S m c) (d*m)
    (Row.abs_gadget_le_one a hbd x S N m c hc hN hNc) (Row.hasDegreeLE_gadget a d ha x S m c)
  have he (b : β) : f x-f (flipSet x (S b)) =
      Row.gadget a x S m c (Row.zero β)-Row.gadget a x S m c (Row.unit b) := by
    rw [Row.gadget_zero,Row.gadget_unit a x S m hm b,←hfa x,←hfa (flipSet x (S b))]
  simp_rw [he]
  exact hk.trans_eq (by push_cast; ring)

/-- Filmus–Hatami–Keller–Lifshitz pointwise sensitivity in the paper's full-difference normalization. -/
theorem pointwise {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (f : Cube ι → ℝ)
    (hf : ∀ x, |f x|≤1) (hd : HasDegreeLE f d) (x : Cube ι) :
    ∑ i, |f x-f (flipSet x {i})| ≤ 2*(d:ℝ)^2 := by
  have hN (i : ι) : (univ.filter fun j : ι => i ∈ ({j} : Finset ι)).card ≤ 1 := by
    simp [Finset.filter_eq]
  simpa using sharp_block d f hf hd x ι (fun i => {i}) 1 1 Nat.one_pos hN (by norm_num [Real.cos_pi])


end
end Qatlib.Papers.Influence26.InfluenceBound.SharpSensitivity
