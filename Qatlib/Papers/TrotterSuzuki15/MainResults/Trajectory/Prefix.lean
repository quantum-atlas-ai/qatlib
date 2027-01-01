/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source series dominates every measured prefix remainder
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The normalized conjugation coefficient for any prefix admits
the source bound on the exact evolved state. No product-formula
trajectory or operator-norm replacement enters the bound. -/
theorem Profile.coeff_le {hs : List (Matrix I I ℂ)} {v : Space I} {t : ℝ} {b : ℕ → ℝ}
    (h : Profile hs v t b) (xs : List (Matrix I I ℂ)) {B : Matrix I I ℂ}
    (hB : Letter hs B) (hxs : ∀ X ∈ xs, Letter hs X) (j : ℕ)
    {s : ℝ} (hs' : s ∈ Icc 0 t) :
    ‖onState (orbit hs.sum v s) (pfConjCoeff xs B j)‖ ≤ weight xs.length j * b j := by
  apply coefficient xs B j (onState (orbit hs.sum v s)).toLinearMap
  intro w hw hm
  obtain ⟨Y,hy,a,ha,rfl⟩ := hB
  obtain ⟨z,hz,hmz,c,hc,he⟩ := strip_scales hs w Y ha.le (fun X hx => hxs X (hm X hx))
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,← hw,← hz]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h s hs' Y hy z hmz)

/-- At each prefix the time-weighted degree-j term of the actual
word is controlled by the matching term of the source series. -/
theorem Profile.term_le {hs : List (Matrix I I ℂ)} {v : Space I} {t : ℝ} {b : ℕ → ℝ}
    (h : Profile hs v t b) (hb : ∀ j, 0 ≤ b j) {N : ℕ} (hN : 0 < N)
    (xs : List (Matrix I I ℂ)) (hn : xs.length ≤ N) {B : Matrix I I ℂ}
    (hB : Letter hs B) (hxs : ∀ X ∈ xs, Letter hs X) (j : ℕ)
    {s u d : ℝ} (hs' : s ∈ Icc 0 t) (hu : u ∈ Icc 0 d) :
    ‖onState (orbit hs.sum v s) (u^j • pfConjCoeff xs B j)‖ ≤ rate N d b j := by
  obtain ⟨hu,hd⟩ := hu
  have hf := factor_nn N j
  have hbj := hb j
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ u^j * (weight xs.length j * b j) :=
      mul_le_mul_of_nonneg_left (h.coeff_le xs hB hxs j hs') (by positivity)
    _ = weight 1 j * ((xs.length:ℝ) * u)^j * b j := by
      rw [weight,weight,mul_pow,one_pow]
      ring
    _ ≤ (factor N j)^j * ((N:ℝ) * d)^j * b j := by
      gcongr
      exact weight_le_factor hN
    _ = rate N d b j := by rw [rate,mul_assoc (factor N j),← mul_pow]

/-- Bound a tail by taking limits of finite sums after removing the
same initial polynomial from each sum. -/
theorem limit_tail {E : Type} [NormedAddCommGroup E] (a : ℕ → E) {x : E}
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 x))
    (q : ℕ) {f : ℕ → ℝ} (hf : Summable f) (h : ∀ i, ‖a (q+i)‖ ≤ f i) :
    ‖x - ∑ i ∈ Finset.range q, a i‖ ≤ ∑' i, f i := by
  have ht := ((ha.comp (tendsto_add_atTop_nat q)).sub_const
    (∑ i ∈ Finset.range q, a i)).norm
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,add_comm n q,Finset.sum_range_add,
    add_sub_cancel_left]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans
    (hf.sum_le_tsum _ fun i _ => (norm_nonneg _).trans (h i)))

/-- Prefix error at the specified exact state, uniformly over the
interior of one time step. -/
theorem Profile.prefix_le {hs : List (Matrix I I ℂ)} {v : Space I} {t : ℝ} {b : ℕ → ℝ}
    (h : Profile hs v t b) (hb : ∀ j, 0 ≤ b j) {N : ℕ} (hN : 0 < N)
    (xs : List (Matrix I I ℂ)) (hn : xs.length ≤ N) {B : Matrix I I ℂ}
    (hB : Letter hs B) (hxs : ∀ X ∈ xs, Letter hs X) (hskew : ∀ X ∈ xs, Xᴴ = -X)
    (q : ℕ) {s u d : ℝ} (hs' : s ∈ Icc 0 t) (hu : u ∈ Icc 0 d)
    (hf : Summable fun i : ℕ => rate N d b (q+i)) :
    ‖onState (orbit hs.sum v s) (pfConjWord xs B u - pfConjTrunc xs B q u)‖ ≤
      series q N d b := by
  let L := onState (orbit hs.sum v s)
  let a := fun j : ℕ => L (u^j • pfConjCoeff xs B j)
  have he (n : ℕ) : L (pfConjTrunc xs B n u) = ∑ j ∈ Finset.range n, a j := by
    rw [pfConjTrunc,Finset.sum_range,map_sum]
  have ht := (L.continuous.tendsto _).comp (trunc_limit xs B u hskew)
  simp only [Function.comp_def,he] at ht
  change ‖L _‖ ≤ _
  rw [map_sub,he]
  exact limit_tail a ht q hf fun i => h.term_le hb hN xs hn hB hxs (q+i) hs' hu

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
