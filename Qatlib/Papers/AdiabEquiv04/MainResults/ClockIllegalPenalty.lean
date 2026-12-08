/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.EndpointPenalties

@[expose] public section

/-!
# The illegal-clock penalty in the three-local construction

In [AharonovEtAl2007Adiabatic], printed pp. 17–18, the penalty
is zero on legal unary clocks. On the orthogonal complement a
unit vector has energy at least J for the penalty weighted by J.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A computational word and a time index coordinatize the legal-clock subspace. -/
abbrev LegalClockBasis (n L : ℕ) := CompBasis n × Fin (L + 1)

/-- The legal-clock basis vector at a computational word and clock time. -/
def legalClockCoord (n L : ℕ) (x : LegalClockBasis n L) : TotalBasis n L :=
  (x.1, legalClock L x.2)

/-- Distinct legal coordinates represent distinct physical configurations. -/
theorem legal_clock_coord_injective (n L : ℕ) : Function.Injective (legalClockCoord n L) := by
  intro a b h
  have h₁ := congrArg (fun x : TotalBasis n L => x.1) h
  have h₂ := congrArg (fun x : TotalBasis n L => x.2) h
  exact Prod.ext h₁ (legal_clock_injective L h₂)

/-- The coordinate inclusion of the entire legal-clock subspace. -/
def legalClockEmbed (n L : ℕ) : Matrix (TotalBasis n L) (LegalClockBasis n L) ℂ :=
  fun x t => if x = legalClockCoord n L t then 1 else 0

/-- The adjoint reads exactly the legal components of a physical vector. -/
theorem legal_clock_embed_adjoint {n L : ℕ} (v : Vector (TotalBasis n L)) (t : LegalClockBasis n L) :
    ((legalClockEmbed n L)ᴴ *ᵥ v) t = v (legalClockCoord n L t) := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (legalClockCoord n L t)]
  · simp [Matrix.conjTranspose_apply, legalClockEmbed]
  · intro x _ hx
    simp [Matrix.conjTranspose_apply, legalClockEmbed, hx]
  · simp

/-- The inclusion preserves all inner products. -/
theorem legal_clock_embed_isometry (n L : ℕ) :
    (legalClockEmbed n L)ᴴ * legalClockEmbed n L = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (legalClockCoord n L a)]
  · simp [Matrix.conjTranspose_apply, legalClockEmbed, (legal_clock_coord_injective n L).eq_iff,
      Matrix.one_apply]
  · intro x _ hx
    simp [Matrix.conjTranspose_apply, legalClockEmbed, hx]
  · simp

/-- An included vector has no amplitude at any illegal clock coordinate. -/
theorem legal_clock_embed_zero {n L : ℕ} (v : Vector (LegalClockBasis n L)) (x : TotalBasis n L)
    (hx : ¬ legalClockProp n L x) : (legalClockEmbed n L *ᵥ v) x = 0 := by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro a _
  have h : x ≠ legalClockCoord n L a := fun he => hx ⟨a.2, congrArg Prod.snd he⟩
  simp [legalClockEmbed, h]

/-- A vector orthogonal to the legal-clock subspace vanishes at every legal coordinate. -/
theorem zero_of_legal_clock_orth {n L : ℕ} (v : Vector (TotalBasis n L))
    (hv : (legalClockEmbed n L)ᴴ *ᵥ v = 0) (x : TotalBasis n L)
    (hx : legalClockProp n L x) : v x = 0 := by
  obtain ⟨t, ht⟩ := hx
  have he : legalClockCoord n L (x.1, t) = x := Prod.ext rfl ht.symm
  have hc := congrFun hv (x.1, t)
  rw [legal_clock_embed_adjoint v (x.1, t), he] at hc
  exact hc

/-- The two coordinate tests for an adjacent illegal rise in the unary clock. -/
def ClockRise {n L : ℕ} (hL : 2 ≤ L) (i : Fin (L - 1)) (x : TotalBasis n L) : Prop :=
  x.2 ⟨i.val, by omega⟩ = 0 ∧ x.2 ⟨i.val + 1, by omega⟩ = 1

/-- The two tests for an illegal rise are decidable. -/
instance {n L : ℕ} (hL : 2 ≤ L) (i : Fin (L - 1)) : DecidablePred (ClockRise (n := n) hL i) :=
  fun x => by
    unfold ClockRise
    infer_instance

/-- A legal clock has no adjacent rise. -/
private theorem not_rise_of_legal {n L : ℕ} (hL : 2 ≤ L) (i : Fin (L - 1))
    (x : TotalBasis n L) (hx : legalClockProp n L x) : ¬ ClockRise hL i x := by
  obtain ⟨t, ht⟩ := hx
  unfold ClockRise
  rw [ht]
  intro h
  by_cases hi : i.val < t.val
  · simp [legalClock, hi] at h
  · have hj : ¬ i.val + 1 < t.val := by omega
    simp [legalClock, hj] at h

/-- An illegal clock has at least one adjacent rise. -/
theorem rise_of_not_legal {n L : ℕ} (hL : 2 ≤ L) (x : TotalBasis n L)
    (hx : ¬ legalClockProp n L x) : ∃ i : Fin (L - 1), ClockRise hL i x := by
  classical
  by_contra! hn
  exact hx (legal_clock_of_no_rise hL x.2 hn)

/-- The physical clock penalty annihilates every vector in the included subspace. -/
theorem clock_penalty_annihilates_legal {n L : ℕ} (hL : 2 ≤ L) (v : Vector (LegalClockBasis n L)) :
    Hclock n L hL *ᵥ (legalClockEmbed n L *ᵥ v) = 0 := by
  change (∑ i : Fin (L - 1), basisProj (ClockRise (n := n) hL i)) *ᵥ
    (legalClockEmbed n L *ᵥ v) = 0
  rw [finset_sum_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  funext x
  rw [basisProj_mulVec]
  change (if ClockRise hL i x then (legalClockEmbed n L *ᵥ v) x else 0) = 0
  split_ifs with hx
  · exact legal_clock_embed_zero v x (fun he => not_rise_of_legal hL i x he hx)
  · rfl

/-- The unweighted clock penalty costs at least one on a unit vector supported on illegal clocks. -/
theorem illegal_clock_energy_ge_one {n L : ℕ} (hL : 2 ≤ L) (v : Vector (TotalBasis n L))
    (hn : IsNormalized v) (hv : (legalClockEmbed n L)ᴴ *ᵥ v = 0) :
    1 ≤ rayleigh (Hclock n L hL) v := by
  change 1 ≤ rayleigh (∑ i : Fin (L - 1), basisProj (ClockRise (n := n) hL i)) v
  rw [rayleigh_finset_sum]
  simp only [rayleigh_basisProj]
  rw [Finset.sum_comm]
  calc
    1 = ∑ x : TotalBasis n L, Complex.normSq (v x) := hn.symm
    _ ≤ ∑ x : TotalBasis n L, ∑ i : Fin (L - 1),
        if ClockRise hL i x then Complex.normSq (v x) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : legalClockProp n L x
      · simp [zero_of_legal_clock_orth v hv x hx]
      · obtain ⟨i, hi⟩ := rise_of_not_legal hL x hx
        have he := Finset.single_le_sum
          (f := fun j : Fin (L - 1) => if ClockRise hL j x then Complex.normSq (v x) else 0)
          (fun j _ => by
            split_ifs
            · exact Complex.normSq_nonneg _
            · exact le_rfl) (Finset.mem_univ i)
        simpa only [ite_eq_left hi] using he

/-- The actual weighted clock penalty satisfies the lower-energy premise of Lemma 3.17. -/
theorem weighted_illegal_clock_energy {n L : ℕ} (hL : 2 ≤ L) (J : ℝ) (hJ : 0 ≤ J)
    (v : Vector (TotalBasis n L)) (hn : IsNormalized v) (hv : (legalClockEmbed n L)ᴴ *ᵥ v = 0) :
    J ≤ rayleigh (Jclock n L hL J).mat v := by
  change J ≤ rayleigh ((J : ℂ) • Hclock n L hL) v
  rw [rayleigh_real_smul]
  simpa using mul_le_mul_of_nonneg_left (illegal_clock_energy_ge_one hL v hn hv) hJ

end Qatlib.Papers.AdiabEquiv04.MainResults
