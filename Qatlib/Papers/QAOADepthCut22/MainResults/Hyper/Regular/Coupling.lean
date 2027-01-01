/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Law
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.SpinDensity

@[expose] public section

/-!
# Selecting a regular path from its marginal events

All graph pairs must be realized on one joint path law. The
coupled overlap gap is imposed separately at each sampled pair
with the anchor. No uniform-in-index probability estimate or
positive mass on graphs of globally large girth is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Filter Topology Sampling

variable {k D L p : ℕ} {ρ a b θ : ℝ}

namespace Law

variable (X : Law k D L)

/-- A single step changes at most ρ times the site count in labels. -/
def smallStep (ρ : ℝ) (i : ℕ) (ω : Fin X.count) : Prop :=
  close (X.edges ω i) (X.edges ω (i+1)) (X.signs ω i) (X.signs ω (i+1)) ρ

/-- Signed energy per site of the indicated instance and string. -/
def energy (i : ℕ) (ω : Fin X.count) (x : Fin (X.sites+1) → Bool) : ℝ :=
  spinDensity (X.edges ω i) (X.signs ω i) x

/-- The coupled gap in the unshifted signed-energy convention of
reference [31], for one fixed parameter on the grid. -/
def energyGap (a b θ : ℝ) (i : ℕ) (ω : Fin X.count) : Prop :=
  ∀ x y, θ ≤ X.energy 0 ω x → θ ≤ X.energy i ω y → overlap x y ∉ Set.Icc a b

/-- At the independent endpoint every qualifying pair is far.
Independence alone does not assert this geometric property. -/
def far (a θ : ℝ) (ω : Fin X.count) : Prop :=
  ∀ x y, θ ≤ X.energy 0 ω x → θ ≤ X.energy L ω y → overlap x y ≤ a

end Law

/-- Sufficient conditions on a joint regular-graph interpolation.
The endpoint clause is an additional input, as in Theorem 4.3
of reference [31]. All five hypotheses concern classical samples. -/
structure Coupling (S : ℕ → Law k D L) (p : ℕ) (ρ a b θ : ℝ) : Prop where
  /-- Sizes grow along the sequence under consideration. -/
  grows : Tendsto (fun j => (S j).sites) atTop atTop
  /-- Adjacent instances have few edited clause labels. -/
  edits : ∀ i < L, Law.typical S (fun j => (S j).smallStep ρ i)
  /-- Coupled gap at each individual noninitial grid point. -/
  avoids : ∀ i < L, Law.typical S (fun j => (S j).energyGap a b θ (i+1))
  /-- Small overlap for all near-optimal pairs at the endpoint. -/
  endpoint : Law.typical S (fun j => (S j).far a θ)
  /-- A random root clause has a tree neighborhood with high
  probability for each fixed path index. -/
  localTree : ∀ i ≤ L, Tendsto (fun j => (S j).meanError p i) atTop (𝓝 0)

variable {S : ℕ → Law k D L}

/-- Extract simultaneous deterministic witnesses. Even if the
conditions for different pairs are highly dependent, the mesh
length L is fixed before taking this size limit. -/
theorem Coupling.to_grids (h : Coupling S p ρ a b θ) (hD : 0 < D) :
    grids k D p L ρ a b (target k D (θ / densityScale k D)) := by
  intro ε hε N
  obtain ⟨K,hK⟩ := exists_nat_gt N
  have hm := Law.all_of_finite (S := S) (Finset.range L)
    (fun i j ω => (S j).smallStep ρ i ω ∧ (S j).energyGap a b θ (i+1) ω)
    (fun i hi => Law.both (h.edits i (Finset.mem_range.mp hi))
      (h.avoids i (Finset.mem_range.mp hi)))
  have ht := Law.all_of_finite (S := S) (Finset.range (L+1))
    (fun i j ω => (S j).rootError p i ω < ε)
    (fun i hi => Law.few_faults (h.localTree i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hε)
  have hw := Law.witness (Law.both hm (Law.both ht h.endpoint))
  obtain ⟨j,⟨ω,_,hs,hf,he⟩,hn⟩ := (hw.and
    (h.grows.eventually (eventually_ge_atTop (K*(k+1))))).exists
  let X := S j
  have h₀ := Nat.zero_le L
  have hc : K ≤ X.clauses+1 := by
    have hx := edge_count (X.arity ω 0 h₀) (X.degree ω 0 h₀)
    rw [Fintype.card_fin,Fintype.card_fin] at hx
    rw [hx,Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    exact hn.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  refine ⟨X.sites,X.clauses,hK.trans_le (Nat.cast_le.mpr hc),X.edges ω,X.signs ω,?_,
    fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  have henergy (i) (hi : i ≤ L) (x) :=
    high_energy (X.signs ω i) (X.arity ω i hi) (X.degree ω i hi) hD θ x
  refine ⟨X.arity ω,X.degree ω,fun i hi => (hs i (Finset.mem_range.mpr hi)).1,?_,?_⟩
  · intro i hi x hx y hy
    exact (hs i (Finset.mem_range.mpr hi)).2 x y ((henergy 0 h₀ x).mp hx)
      ((henergy (i+1) hi y).mp hy)
  · intro x hx y hy
    exact he x y ((henergy 0 h₀ x).mp hx) ((henergy L le_rfl y).mp hy)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
