/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Interpolation from powered evaluations

[IvanyosEtAl2015], §3 of [arXiv:1502.06631v1](https://arxiv.org/pdf/1502.06631v1)
uses classical field-valued queries and a search over root labels. We formalize interpolation
at a fixed degree and the finite sample-counting argument under a pointwise separation bound.
The character-sum estimate and implementations of root finding and quantum search are
outside this model. Equivalence here is equality of the powered evaluation functions.
-/

@[expose] public section

namespace Qatlib.Papers.PowerInterp15

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- The powered evaluation oracle on the base field. -/
def poweredEval (e : ℕ) (f : F[X]) (x : F) : F :=
  f.eval x ^ e

/-- With an upper degree bound of one, the monic polynomials `1` and
`X + 1` agree at the single interpolation node zero. They give different
oracle values at one with exponent one. Thus the interpolation step in
Section 3.3 requires the prescribed exact degree. -/
theorem at_most_degree_one_not_unique :
    let f : F[X] := 1
    let g : F[X] := X + C 1
    f.Monic ∧ g.Monic ∧ f.natDegree ≤ 1 ∧ g.natDegree ≤ 1 ∧
      poweredEval 1 f 0 = poweredEval 1 g 0 ∧ poweredEval 1 f 1 ≠ poweredEval 1 g 1 := by
  dsimp only
  refine ⟨monic_one, monic_X_add_C _, by simp, by simp, ?_, ?_⟩
  · simp [poweredEval]
  · simp [poweredEval]

/-- Two polynomials are indistinguishable by base-field powered evaluation. -/
def OracleEquivalent (e : ℕ) (f g : F[X]) : Prop :=
  ∀ x : F, poweredEval e f x = poweredEval e g x

/-- Interpolate a degree-d monic candidate using d prescribed evaluations. -/
noncomputable def monicInterpolant {d : ℕ} (nodes values : Fin d → F) : F[X] :=
  X ^ d + Lagrange.interpolate Finset.univ nodes (fun i => values i - nodes i ^ d)

/-- The monic candidate takes the prescribed values at distinct interpolation nodes. -/
theorem eval_monicInterpolant {d : ℕ} {nodes : Fin d → F} (hn : Function.Injective nodes)
    (values : Fin d → F) (i : Fin d) : (monicInterpolant nodes values).eval (nodes i) = values i := by
  unfold monicInterpolant
  rw [eval_add, eval_pow, eval_X, Lagrange.eval_interpolate_at_node _ hn.injOn (Finset.mem_univ i)]
  ring

/-- Distinct interpolation nodes yield a monic candidate of the prescribed degree. -/
theorem monicInterpolant_spec {d : ℕ} {nodes : Fin d → F} (hn : Function.Injective nodes)
    (values : Fin d → F) :
    (monicInterpolant nodes values).Monic ∧ (monicInterpolant nodes values).degree = d := by
  have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (fun i => values i - nodes i ^ d) hn.injOn
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  refine ⟨monic_X_pow_add hlt, ?_⟩
  unfold monicInterpolant
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  simpa only [degree_X_pow] using hlt

/-- A monic input of exact degree d is reconstructed from its evaluations on d distinct nodes. -/
theorem monicInterpolant_of_eval {d : ℕ} {nodes : Fin d → F} (hn : Function.Injective nodes)
    (f : F[X]) (hf : f.Monic) (hd : f.degree = d) :
    monicInterpolant nodes (fun i => f.eval (nodes i)) = f := by
  have hdeg : (f - X ^ d).degree < ((Finset.univ : Finset (Fin d)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin, ← hd]
    have hsame : f.degree = (X ^ d : F[X]).degree := by rwa [degree_X_pow]
    exact degree_sub_lt_left hsame hf.ne_zero (hf.trans (monic_X_pow d).symm)
  have hi := Lagrange.eq_interpolate_of_eval_eq (f := f - X ^ d)
    (r := fun i => f.eval (nodes i) - nodes i ^ d) hn.injOn hdeg
    (by
      intro i _
      rw [eval_sub, eval_pow, eval_X])
  rw [monicInterpolant, ← hi, add_comm, sub_add_cancel]

variable [Fintype F] [DecidableEq F]

/-- The source oracle uses a positive exponent dividing the order of the multiplicative group. -/
def ValidExponent (F : Type*) [Field F] [Fintype F] (e : ℕ) : Prop :=
  0 < e ∧ e ∣ Fintype.card F - 1

/-- The field points where two powered evaluations agree. -/
def agreementPoints (e : ℕ) (f g : F[X]) : Finset F :=
  Finset.univ.filter (fun x => poweredEval e f x = poweredEval e g x)

/-- The ordered sample tuples on which two powered evaluations agree everywhere. -/
def agreeingSamples (e m : ℕ) (f g : F[X]) : Finset (Fin m → F) :=
  Finset.univ.filter (fun xs => ∀ i, poweredEval e f (xs i) = poweredEval e g (xs i))

/-- Uniform independent sampling raises the single-point agreement count to the sample size. -/
theorem card_agreeingSamples (e m : ℕ) (f g : F[X]) :
    (agreeingSamples e m f g).card = (agreementPoints e f g).card ^ m := by
  let equiv : ↥(agreeingSamples e m f g) ≃ (Fin m → ↥(agreementPoints e f g)) :=
    { toFun := fun xs i => ⟨xs.val i, by
        have h := (Finset.mem_filter.mp xs.property).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i⟩⟩
      invFun := fun xs => ⟨fun i => (xs i).val, by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          (Finset.mem_filter.mp (xs i).property).2⟩⟩
      left_inv := fun xs => Subtype.ext (funext fun _ => rfl)
      right_inv := fun xs => funext fun _ => Subtype.ext rfl }
  simpa [Fintype.card_fun] using Fintype.card_congr equiv

/-- For a fixed target, these samples accept at least one distinguishable candidate. -/
noncomputable def badSamples (e m : ℕ) (f : F[X]) (candidates : Finset F[X]) :
    Finset (Fin m → F) := by
  classical
  exact (candidates.filter fun g => ¬ OracleEquivalent e f g).biUnion (agreeingSamples e m f)

/-- A union bound for the probability of accepting any distinguishable candidate.
To obtain a failure probability, divide both sides by the total number of ordered samples. -/
theorem card_badSamples_le (e m a : ℕ) (f : F[X]) (candidates : Finset F[X])
    (hsep : ∀ g ∈ candidates, ¬ OracleEquivalent e f g → (agreementPoints e f g).card ≤ a) :
    (badSamples e m f candidates).card ≤ candidates.card * a ^ m := by
  classical
  let active := candidates.filter fun g => ¬ OracleEquivalent e f g
  change (active.biUnion (agreeingSamples e m f)).card ≤ _
  calc
    _ ≤ ∑ g ∈ active, (agreeingSamples e m f g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ active, a ^ m := by
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨hgc, hgn⟩ := Finset.mem_filter.mp hg
      rw [card_agreeingSamples]
      exact Nat.pow_le_pow_left (hsep g hgc hgn) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- Every accepted candidate is observationally equivalent on a sample outside the bad set. -/
theorem oracleEquivalent_of_agrees_on_good_sample (e m : ℕ) (f g : F[X])
    (candidates : Finset F[X]) (hg : g ∈ candidates) (xs : Fin m → F)
    (hgood : xs ∉ badSamples e m f candidates)
    (hagree : ∀ i, poweredEval e f (xs i) = poweredEval e g (xs i)) :
    OracleEquivalent e f g := by
  classical
  by_contra hne
  apply hgood
  unfold badSamples
  exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hne⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagree⟩⟩

/-- Root labels for a degree-d candidate form a search space of size e to the power d. -/
theorem card_root_labels (e d : ℕ) : Fintype.card (Fin d → Fin e) = e ^ d := by
  simp

/-- One trial queries d interpolation nodes and m validation points, counting repeats. -/
theorem card_classical_query_slots (d m : ℕ) : Fintype.card (Fin d ⊕ Fin m) = d + m := by
  simp

end Qatlib.Papers.PowerInterp15
