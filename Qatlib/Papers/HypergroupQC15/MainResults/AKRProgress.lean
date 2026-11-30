/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Progress from repeated AKR samples

[BermejoVegaZatloukal2015], Lemma 5
([arXiv:1509.05806v2](https://arxiv.org/abs/1509.05806v2)).
The normalized conjugacy-class sizes on a nontrivial finite quotient have squared
Euclidean norm at most one half. Equation (37) identifies this with the probability
of a trivial label in AKR. Given that identification and independent samples,
the probability of failing to shrink the candidate subgroup decays exponentially.
The Fourier derivation of equation (37) and recursive subgroup recovery are outside
this module's scope.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.HypergroupQC15.MainResults

open scoped BigOperators Classical

/-- For a finite group, the mass of a conjugacy class under the uniform group distribution. -/
def conjugacyMass {G : Type*} [Group G] (c : ConjClasses G) : ℝ :=
  (c.carrier.ncard : ℝ) / Nat.card G

/-- In a nontrivial finite group each conjugacy class occupies at most half the group. -/
theorem conjugacy_mass_le_half {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (c : ConjClasses G) : conjugacyMass c ≤ 1 / 2 := by
  classical
  revert c
  rw [ConjClasses.forall_isConj]
  intro g
  have hproper : (ConjClasses.mk g).carrier ≠ Set.univ := by
    intro hall
    have hconj (x : G) : IsConj x g := ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp (show x ∈ (ConjClasses.mk g).carrier by simp [hall]))
    have hg : g = 1 := isConj_one_right.mp (hconj 1)
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (isConj_one_left.mp (hg ▸ hconj x))
  have hlt := Set.ncard_lt_card hproper
  have heq : (ConjClasses.mk g).carrier.ncard * Nat.card (MulAction.stabilizer (ConjAct G) g)
      = Nat.card G := by
    rw [← Nat.card_coe_set_eq, ← ConjAct.orbit_eq_carrier_conjClasses, ← Nat.card_prod]
    exact Nat.card_congr ((MulAction.orbitProdStabilizerEquivGroup (ConjAct G) g).trans
      (ConjAct.toConjAct (G := G)).toEquiv.symm)
  have hindex : 2 ≤ Nat.card (MulAction.stabilizer (ConjAct G) g) := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (ConjClasses.mk g).carrier.ncard (show
      Nat.card (MulAction.stabilizer (ConjAct G) g) ≤ 1 by omega)
    rw [heq, mul_one] at hle
    omega
  have htwice := Nat.mul_le_mul_left (ConjClasses.mk g).carrier.ncard hindex
  rw [heq] at htwice
  have hpos : 0 < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos (α := G)
  apply (div_le_iff₀ hpos).mpr
  have hreal : ((ConjClasses.mk g).carrier.ncard : ℝ) * 2 ≤ Nat.card G := by
    exact_mod_cast htwice
  linarith

/-- The probability that two independent uniform elements of a nontrivial finite group
lie in the same conjugacy class is at most one half. The collision probability is the
squared Euclidean norm of the class-mass vector. -/
theorem conjugacy_collision_le_half {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    [Fintype (ConjClasses G)] :
    ‖(WithLp.toLp 2 (conjugacyMass (G := G)) : EuclideanSpace ℝ (ConjClasses G))‖ ^ 2
      ≤ 1 / 2 := by
  classical
  have hsum : ∑ c : ConjClasses G, conjugacyMass c = 1 := by
    simp only [conjugacyMass, ← Finset.sum_div, ← Nat.cast_sum]
    have hcard : ∑ c : ConjClasses G, c.carrier.ncard = Nat.card G := by
      simp only [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
      exact sum_conjClasses_card_eq_card G
    rw [hcard, div_self (by exact_mod_cast (Nat.card_pos (α := G)).ne')]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ c : ConjClasses G, conjugacyMass c * (1 / 2) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (conjugacy_mass_le_half c)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = 1 / 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- If each sampled kernel contains the hidden subgroup, their intersection does too.
For independent samples, the total probability of the whole group surviving is the
trivial-label probability raised to the sample count. The quotient collision law gives
probability at least `1 - (1/2)^trials` of a strict subgroup. -/
theorem akr_kernel_intersection_progress {G L : Type*} [Group G] [Fintype L]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] [Nontrivial (G ⧸ N)]
    [Fintype (ConjClasses (G ⧸ N))] (kernel : L → Subgroup G) (trivial : L)
    (hkernel : ∀ l, N ≤ kernel l)
    (htrivial : ∀ l, kernel l = ⊤ ↔ l = trivial)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (hp_sum : ∑ l, p l = 1)
    (hlaw : p trivial =
      ‖(WithLp.toLp 2 (conjugacyMass (G := G ⧸ N)) :
          EuclideanSpace ℝ (ConjClasses (G ⧸ N)))‖ ^ 2)
    (trials : ℕ) :
    (∀ labels : Fin trials → L, N ≤ ⨅ i, kernel (labels i)) ∧
    (∑ labels : Fin trials → L, if (⨅ i, kernel (labels i)) = ⊤ then
        ∏ i, p (labels i) else 0) = p trivial ^ trials ∧
    1 - (1 / 2 : ℝ) ^ trials ≤
      ∑ labels : Fin trials → L, if (⨅ i, kernel (labels i)) < ⊤ then
        ∏ i, p (labels i) else 0 := by
  classical
  have hfail :
      (∑ labels : Fin trials → L, if (⨅ i, kernel (labels i)) = ⊤ then
        ∏ i, p (labels i) else 0) = p trivial ^ trials := by
    have hall (labels : Fin trials → L) :
        (⨅ i, kernel (labels i)) = ⊤ ↔ labels = fun _ => trivial := by
      constructor
      · intro heq
        funext i
        apply (htrivial (labels i)).mp
        exact top_le_iff.mp (heq ▸ iInf_le (fun j => kernel (labels j)) i)
      · rintro rfl
        exact top_le_iff.mp (le_iInf fun i => (htrivial trivial).mpr rfl ▸ le_rfl)
    simp only [hall]
    rw [Finset.sum_eq_single (fun _ : Fin trials => trivial)]
    · simp
    · intro labels _ hne
      simp [hne]
    · simp
  have hbound : p trivial ^ trials ≤ (1 / 2 : ℝ) ^ trials := by
    apply pow_le_pow_left₀ (hp trivial) _ trials
    rw [hlaw]
    exact conjugacy_collision_le_half
  refine ⟨fun labels => le_iInf fun i => hkernel (labels i), hfail, ?_⟩
  have htotal : (∑ labels : Fin trials → L, ∏ i, p (labels i)) = 1 := by
    rw [← Fintype.sum_pow, hp_sum, one_pow]
  have hpartition :
      (∑ labels : Fin trials → L, if (⨅ i, kernel (labels i)) = ⊤ then
        ∏ i, p (labels i) else 0) +
      (∑ labels : Fin trials → L, if (⨅ i, kernel (labels i)) < ⊤ then
        ∏ i, p (labels i) else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← htotal]
    refine Finset.sum_congr rfl fun labels _ => ?_
    by_cases h : (⨅ i, kernel (labels i)) = ⊤ <;> simp [lt_top_iff_ne_top, h]
  linarith

end Qatlib.Papers.HypergroupQC15.MainResults
