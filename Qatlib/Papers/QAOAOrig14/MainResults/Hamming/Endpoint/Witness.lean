/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Rows
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching real chain eigenvectors with the complex spectral minimum
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

variable {u : Fin (n+1) → ℝ}

/-- The real and complex Rayleigh minima of the confined path agree exactly. -/
theorem energy_eq (hu : Tunneling.Ground (well n s) u) :
    mean u (well n s) = groundEnergy (aux n s) := by
  refine le_antisymm ?_ (ground_compare (well_self n s) u hu.1)
  have ha := well_self n s
  have h := (ground_isLeast (lift_self ha)).1
  rw [lift_spectrum,ha.spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨i,hi⟩ := h
  let v : Fin (n+1) → ℝ := ⇑(ha.eigenvectorBasis i)
  have hv : ∑ j, (v j)^2 = 1 := eigenvector_norm ha i
  have he : well n s *ᵥ v = ha.eigenvalues i • v := ha.mulVec_eigenvectorBasis _
  exact (hu.2 v hv).trans_eq ((mean_of_eigen he hv).trans hi)

private theorem chain_full (hn : 10000 ≤ n) (hs : s < 1)
    (hu : Tunneling.Ground (well n s) u)
    (he : well n s *ᵥ u = mean u (well n s) • u) (k : Fin (n+1)) : u k ≠ 0 := by
  have ha := well_self n s
  have ho := well_off n hs.le
  have ht (i : Fin n) : u i.castSucc = 0 ↔ u i.succ = 0 := by
    have h : well n s i.castSucc i.succ < 0 := by linarith only [hs,coupling_floor hn hs.le i]
    have h' : well n s i.succ i.castSucc = well n s i.castSucc i.succ := by
      simpa using ha.apply i.castSucc i.succ
    exact ⟨fun e => propagate ha ho hu he e h,fun e => propagate ha ho hu he e (h'.trans_lt h)⟩
  have all (i : Fin (n+1)) : u i = 0 ↔ u 0 = 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (ht j).symm.trans ih
  intro hk
  have hz (i) := (all i).mpr ((all k).mp hk)
  have hm := hu.1
  simp [hz] at hm

/-- A strictly positive real ground eigenvector paired with an orthogonal unit
vector whose energy difference is the ordered gap of this same matrix. -/
theorem witness (hn : 10000 ≤ n) (hs : s < 1) :
    ∃ x y : Fin (n+1) → ℝ, (∀ i, 0 < x i) ∧ (∑ i, x i^2) = 1 ∧
      well n s *ᵥ x = groundEnergy (aux n s) • x ∧
      (∑ i, y i^2) = 1 ∧ x ⬝ᵥ y = 0 ∧
      mean y (well n s) = groundEnergy (aux n s)+lowTwoGapD (well n s) (well_self n s) := by
  have ha := well_self n s
  have ho := well_off n hs.le
  obtain ⟨v,y,hv,hy,_,he,hf⟩ := ground_pair ha (by rw [Fintype.card_fin]; omega)
  let x := fun i => |v i|
  have hx : ∑ i, x i^2 = 1 := by simp only [x,sq_abs,hv.1]
  have hxe : well n s *ᵥ x = mean v (well n s) • x := abs_eigen ha ho hv he
  have hp := chain_positive ha (by omega : 0 < n) ho
    (fun i => by linarith only [hs,coupling_floor hn hs.le i])
  refine ⟨x,y,fun i => abs_pos.mpr (chain_full hn hs hv he i),hx,?_,hy,?_,?_⟩
  · rw [← energy_eq hv,hxe]
  · have ht : (well n s)ᵀ = well n s := by ext i j; simpa using ha.apply i j
    have h : x ⬝ᵥ (well n s *ᵥ y) = (well n s *ᵥ x) ⬝ᵥ y := by
      rw [dotProduct_mulVec,← mulVec_transpose,ht]
    rw [hxe,hf,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
    apply (mul_eq_zero.mp (show lowTwoGapD (well n s) ha*(x ⬝ᵥ y) = 0 by
      linarith only [h])).resolve_left hp.ne'
  · rw [mean_of_eigen hf hy,energy_eq hv]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
