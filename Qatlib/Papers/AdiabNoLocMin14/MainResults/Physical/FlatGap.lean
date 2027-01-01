/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.CosineRow
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GroundMixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Read the first two eigenvalues from all the cosine modes

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ}

namespace Cosine

open Real

/-- The real symmetric matrix of the flat path. -/
abbrev symmetric (n : ℕ) := graph_real (SimpleGraph.pathGraph n) 0

/-- An explicit cosine vector has nonzero overlap with at least one spectral coordinate. -/
theorem occurs (hn : 2 ≤ n) (m : Fin n) :
    ∃ i, (symmetric n).eigenvalues i = rate m := by
  let h := symmetric n
  obtain ⟨i,hi⟩ : ∃ i, vector m ⬝ᵥ mode h i ≠ 0 := by
    by_contra! he
    have hm := mode_mass h (vector m)
    simp only [he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero] at hm
    exact (mass_pos (nonzero m)).ne hm
  refine ⟨i,mul_right_cancel₀ hi ?_⟩
  have he := move h (vector m) (mode h i)
  have hv := solves hn m
  unfold IsEigenstate at hv
  rw [mode_action,hv,dotProduct_smul,dotProduct_smul,dotProduct_comm (mode h i),
    smul_eq_mul,smul_eq_mul] at he
  exact he

/-- The strictly increasing list of n rates exhausts the spectrum. -/
theorem covers (hn : 2 ≤ n) (j : Fin n) :
    ∃ m : Fin n, (symmetric n).eigenvalues j = rate m := by
  choose f hf using occurs hn
  have hi : Function.Injective f := by
    intro x y h
    apply (increasing n).injective
    rw [← hf x,h,hf]
  obtain ⟨m,rfl⟩ := (Finite.injective_iff_surjective.mp hi) j
  exact ⟨m,hf m⟩

/-- The eigenvalue at m = 1 is exactly the first excited energy. -/
theorem first [Nontrivial (Fin n)] (hn : 2 ≤ n) :
    separation (SimpleGraph.pathGraph n) 0 = rate ⟨1,hn⟩ := by
  let z : Fin n := ⟨0,by omega⟩
  let m : Fin n := ⟨1,hn⟩
  have hz : rate z = 0 := by norm_num [rate,theta,z]
  have he : low (symmetric n) = 0 := unshifted _ 0
  have hg : 0 < separation (SimpleGraph.pathGraph n) 0 :=
    gap_pos (chain_connected (by omega)) _
  change 0 < second (symmetric n)-low (symmetric n) at hg
  change second (symmetric n)-low (symmetric n) = rate m
  rw [he,sub_zero] at hg ⊢
  apply le_antisymm
  · obtain ⟨i,hi⟩ := occurs hn m
    have hpos : 0 < rate m := hz ▸ (increasing n) (show z < m from Fin.lt_def.mpr (by
      dsimp only [z,m]; omega))
    have hne : i ≠ bottomIndex (Fin n) := by
      intro he'
      subst i
      exact hpos.ne (he.symm.trans hi)
    exact (second_le (symmetric n) i hne).trans_eq hi
  · obtain ⟨j,hj⟩ := covers hn (nextIndex (Fin n))
    change second (symmetric n) = rate j at hj
    have hjz : j ≠ z := by
      rintro rfl
      exact hg.ne (hj.trans hz).symm
    have hle : m ≤ j := by
      have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      change 1 ≤ j.val
      omega
    exact ((increasing n).monotone hle).trans_eq hj.symm

/-- The exact zero-potential gap printed after equation (72). -/
theorem flat_gap [Nontrivial (Fin n)] :
    separation (SimpleGraph.pathGraph n) 0 = 4*sin (π/(2*n))^2 := by
  have hn : 1 < n := by simpa using (Fintype.one_lt_card (α := Fin n))
  rw [first hn,rate,theta]
  dsimp only
  rw [Nat.cast_one,one_mul,show π/(n:ℝ) = 2*(π/(2*n)) by ring,cos_two_mul_eq_one_sub]
  ring

end Cosine

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
