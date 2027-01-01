/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Profiles
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Commutator coefficient estimates directly on the evolving vector
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Point evaluation on the algebra of domain operators. No
continuity of the evaluation as a map of operators is used. -/
def atVector (v : D) : Operator D →ₗ[ℝ] D where
  toFun Y := Y v
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- For an arbitrary real-linear measurement, the coefficient
of a length-m prefix gains the full m^n/n! convolution weight. -/
theorem jet_bound (xs : List (Flow D)) (B : Operator D) (n : ℕ)
    (L : Operator D →ₗ[ℝ] D) {C : ℝ}
    (h : ∀ w : List (Flow D), w.length = n → (∀ g ∈ w, g ∈ xs) →
      ‖L (nested B w)‖ ≤ C) :
    ‖L (jet (xs.map Flow.gen) B n)‖ ≤ weight xs.length n * C := by
  induction xs generalizing n L with
  | nil =>
    cases n with
    | zero => simpa [weight,jet,nested] using h [] rfl (by simp)
    | succ n => simp [jet,weight]
  | cons g xs ih =>
    rw [List.map_cons,jet,map_sum,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_comm (xs.length:ℝ) 1,← convolution,Finset.sum_mul]
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => ?_
    have ht : ‖L (iterate g.gen j.val (jet (xs.map Flow.gen) B (n-j.val)))‖ ≤
        weight xs.length (n-j.val) * C := by
      refine ih (n-j.val) (L.comp (iterate g.gen j.val)) ?_
      intro w hw hm
      rw [LinearMap.comp_apply,← nested_append]
      apply h
      · rw [List.length_append,List.length_replicate,hw]
        omega
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact List.mem_cons_of_mem _ (hm f hf)
      exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp hf).2)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
    simpa only [weight,one_pow,one_div] using
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (j.val.factorial:ℝ)⁻¹)

variable {hs : List (Flow D)} {v : D} {b : ℕ → ℝ} {g : Flow D}

/-- A measured bracket of a prefix coefficient obeys the source
profile at the total degree, retaining the inner factorial. -/
theorem Measured.iterate_bound (h : Measured hs v b) (hg : Fraction hs g)
    (xs : List (Flow D)) (hx : ∀ f ∈ xs, Fraction hs f)
    {f : Flow D} (hf : Fraction hs f) (j n : ℕ) :
    ‖iterate g.gen n (jet (xs.map Flow.gen) f.gen j) v‖ ≤
      weight xs.length j * b (j+n) := by
  refine jet_bound xs f.gen j ((atVector v).comp (iterate g.gen n)) ?_
  intro w hw hm
  rw [LinearMap.comp_apply,← nested_append]
  have hw' : (w ++ List.replicate n g).length = j+n := by simp [hw]
  rw [← hw']
  apply h.fraction hf
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hx a (hm a ha)
  exact (List.mem_replicate.mp ha).2.symm ▸ hg

/-- A prefix of at most N physical pulses has each weighted
coefficient bounded by the matching term in Eq. (4). -/
theorem Measured.rate (h : Measured hs v b) (hb : ∀ j, 0 ≤ b j) {N : ℕ} (hN : 0 < N)
    (xs : List (Flow D)) (hx : ∀ f ∈ xs, Fraction hs f) (hn : xs.length ≤ N)
    (hg : Fraction hs g) (j : ℕ) {u d : ℝ} (hu : u ∈ Icc 0 d) :
    ‖u^j • jet (xs.map Flow.gen) g.gen j v‖ ≤ Trajectory.rate N d b j := by
  obtain ⟨hu,hd⟩ := hu
  have hf := factor_nn N j
  have hbj := hb j
  have he : ‖jet (xs.map Flow.gen) g.gen j v‖ ≤ weight xs.length j * b j :=
    h.iterate_bound hg xs hx hg j 0
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ u^j * (weight xs.length j * b j) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = weight 1 j * ((xs.length:ℝ) * u)^j * b j := by
      rw [weight,weight,mul_pow,one_pow]; ring
    _ ≤ (factor N j)^j * ((N:ℝ) * d)^j * b j := by
      gcongr
      exact weight_le_factor hN
    _ = Trajectory.rate N d b j := by rw [Trajectory.rate,mul_assoc (factor N j),← mul_pow]

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
