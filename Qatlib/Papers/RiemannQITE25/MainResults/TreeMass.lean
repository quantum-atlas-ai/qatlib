/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.TreeProbe
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Probability of bypassing a join under collective erasure

The joint measurement on the stored control register need only be
complete and recover the specified phase as a channel. For each join
at most half the total probability can be on records whose interaction
components do not connect two sectors of that join. No independence
of the records or of the charges at different joins is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreeMass

open Matrix FlagTree ForkTest FlagObstruction WireSeparation TreeCapacity RecordPartition
open TreeChannel TreeProbe
open Qatlib.Foundations.PureStateMath

variable {W : Type} [Fintype W] [DecidableEq W] {T : FlagTree.Tree W} {j : Fork W}
variable {J : Type} [Fintype J] {K : J → Map W} {d : Address T → ℂ} {r : ℝ}

private theorem sqsum {I : Type} [Fintype I] (x : I → ℂ) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,dotProduct,
    Pi.star_apply,Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The instrument preserves probability on the entire physical
input space, including superpositions with incorrect flag values. -/
theorem conservation (ht : Complete T K) (x : Bits W → ℂ) :
    ∑ k, ∑ y, ‖(readout T (K k) *ᵥ x) y‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  unfold Complete at ht
  simp only [sqsum,Matrix.star_mulVec,← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← dotProduct_sum,← Matrix.sum_mulVec,ht,Matrix.one_mulVec]

/-- The weights are the physical Born probabilities on any normalized
logical input, including entanglement with a finite external system. -/
theorem born (hv : Valid T) (hc : Correct T d K r) (k : J)
    {R : Type} [Fintype R] [DecidableEq R]
    {ψ : QState (Address T × R)} (hψ : Normalized ψ) :
    ∑ y, ‖(TensorGate (readout T (K k) * (pulse T r * encode T d))
      (1 : Matrix R R ℂ) *ᵥ ψ) y‖ ^ 2 = ‖scalar T d (K k)‖ ^ 2 := by
  let U := TensorGate (logical T r) (1 : Matrix R R ℂ)
  have hU : U ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (unitary T r) (by rw [Matrix.mem_unitaryGroup_iff]; simp)
  have hn := normalized_applyGate hU hψ
  rw [transfer hv,← Matrix.mul_assoc]
  have h := FlagChannel.born (erases hv hc) (allMatched T) k hn
  rw [ApplyGate,Matrix.mulVec_mulVec] at h
  unfold U at h
  rw [tensorGate_mul,Matrix.one_mul] at h
  exact h

/-- Records that bypass one specified join have probability at most one half,
including records whose other operations mix distinct parts of the tree. -/
theorem half (hv : Valid T) (hj : j ∈ joins T) (ht : Complete T K)
    (hc : Correct T d K r) (hd : ∀ x, ‖d x‖ = 1)
    (p : J → W → W) (hs : ∀ k S, Respects (p k) S → Separate S (K k)) :
    ∑ k ∈ Finset.univ.filter (fun k => load (p k) j = 0), ‖scalar T d (K k)‖ ^ 2 ≤ 1/2 := by
  choose a ha using physical hv hj
  let B := Finset.univ.filter (fun k => load (p k) j = 0)
  let v := probe j (d ∘ a)
  have hh : 4 * (∑ k ∈ B, ‖scalar T d (K k)‖ ^ 2) ≤ 2 := calc
    _ ≤ ∑ k ∈ B, ∑ y, ‖(readout T (K k) *ᵥ v) y‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have he := detects hv hc hd a ha k (hs k) (Finset.mem_filter.mp hk).2
      exact he.trans (Finset.single_le_sum
        (f := fun y => ‖(readout T (K k) *ᵥ v) y‖ ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ _))
    _ ≤ ∑ k, ∑ y, ‖(readout T (K k) *ᵥ v) y‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg
        (f := fun k => ∑ y, ‖(readout T (K k) *ᵥ v) y‖ ^ 2)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = 2 := (conservation ht v).trans (TreeProbe.size j (fun u => hd (a u)))
  change ∑ k ∈ B, _ ≤ _
  linarith

/-- Each join has expected component load at least one half. -/
theorem expected (hv : Valid T) (hj : j ∈ joins T) (ht : Complete T K)
    (hc : Correct T d K r) (hd : ∀ x, ‖d x‖ = 1)
    (p : J → W → W) (hs : ∀ k S, Respects (p k) S → Separate S (K k)) :
    1/2 ≤ ∑ k, ‖scalar T d (K k)‖ ^ 2 * (load (p k) j : ℝ) := by
  have h := half hv hj ht hc hd p hs
  rw [Finset.sum_filter] at h
  have hh : ∑ k, ‖scalar T d (K k)‖ ^ 2 ≤ ∑ k,
      ((if load (p k) j = 0 then ‖scalar T d (K k)‖ ^ 2 else 0) +
      ‖scalar T d (K k)‖ ^ 2 * (load (p k) j : ℝ)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hz : load (p k) j = 0
    · simp [hz]
    rw [ite_eq_right hz,zero_add]
    exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  rw [TreeChannel.normalized hv hc,Finset.sum_add_distrib] at hh
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.TreeMass
