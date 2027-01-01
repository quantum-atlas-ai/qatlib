/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BeyondSupport
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RootLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting marked sites with only external coherent modes

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {H : Matrix V V ℂ} {ψ χ Z : EuclideanSpace ℂ V} {S F : Finset V}
variable {Y : V → EuclideanSpace ℂ V} {e p t : ℝ}


/-- Both common vectors in the dynamical argument can be used at once.
The energies may differ from site to site. -/
theorem outside_count (hh : H.IsHermitian) (hk : ∀ v, ‖op H v‖ ≤ ‖v‖)
    (hd : 0 < δ) (hm : 0 ≤ M) (hn : (Fintype.card V:ℝ) ≤ M^2)
    (hx : ‖ψ‖ = 1)
    (hy : ∀ i ∈ S, ∃ e, Coherent H ψ i T e σ q ∧ 1+δ ≤ |e|) :
    δ*q*S.card ≤ 2*M+2*S.card*σ := by
  have hs (i) (hi : i ∈ S) : ∃ Z : EuclideanSpace ℂ V,
      (∃ e, Mode (H-mark i) e σ Z ∧ 1+δ ≤ |e|) ∧
      q ≤ ‖⟪Z,ψ⟫_ℂ‖+‖⟪Z,walk H T ψ⟫_ℂ‖ := by
    obtain ⟨e,⟨Z,hz,hq⟩,he⟩ := hy i hi
    refine ⟨Z,⟨e,hz,he⟩,?_⟩
    exact hq.elim (fun h => h.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (fun h => h.trans (le_add_of_nonneg_left (norm_nonneg _)))
  choose! Y he hy' using hs
  have hl := Finset.sum_le_sum hy'
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hl
  have h₁ := outside_total hh hk hd hm hn he hx.le
  have h₂ := outside_total hh hk hd hm hn he
    (show ‖walk H T ψ‖ ≤ 1 by rw [walk_norm hh,hx])
  unfold weightAt at h₁ h₂
  linarith [mul_le_mul_of_nonneg_left hl hd.le]

/-- If all local approximate modes in the successful set lie beyond
the free support, then success on the entire set is impossible. -/
theorem external_impossible (h : Budget C ε a d p t b)
    (hh : H.IsHermitian) (hk : ∀ v, ‖op H v‖ ≤ ‖v‖) (hx : ‖ψ‖ = 1)
    (hm : 0 < M) (hn : (Fintype.card V:ℝ) = M^2) (ht : 0 ≤ T) (hc : T ≤ C*M)
    (hs : 0 < σ) (hd : 0 < δ) (hl : d/M^2 ≤ (ε/2)^2)
    (hu : 8 ≤ p*ε*σ*M) (hv : 4*σ ≤ δ*(ε/16*t))
    (hw : 8 < δ*(ε/16*t)*a*M)
    (hf : a*M^2 ≤ S.card) (he : ∀ i ∈ S, ε ≤ ‖⟪ket i,walk (H-mark i) T ψ⟫_ℂ‖)
    (hout : ∀ i ∈ S, ∀ e, Localized H i e σ ((ε/16*t)^2) → 1+δ < |e|) :
    False := by
  have hp := h.scale
  have hε := h.amplitude
  have hr := h.mass
  have h₁ : 2*(C+1)*M^2 ≤ d*(S.card:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right h.trim (sq_nonneg M),
      mul_le_mul_of_nonneg_left hf h.source.le]
  obtain ⟨D,hD,hcD,hg⟩ := light_sites hh hx ht hm hc h.source hε hl S h₁
  have h₂ (i : V) (hi : i ∈ D) :
      ∃ e, Coherent H ψ i T e σ (ε/16*t) ∧ 1+δ ≤ |e| := by
    obtain ⟨e,hz,hc'⟩ := site_witness hh hx ht hε (mul_pos hp hm) hs hr
      (h.allowance hm hc hs hu) (hg i hi).1 (light_change (he i (hD hi)) (hg i hi).2)
    exact ⟨e,hc',(hout i (hD hi) e hz).le⟩
  have hj := outside_count hh hk hd hm.le hn.le hx h₂
  linarith [mul_le_mul_of_nonneg_left (hf.trans hcD)
    (show 0 ≤ δ*(ε/16*t) by positivity),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) D.card),
    mul_lt_mul_of_pos_right hw hm]

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
