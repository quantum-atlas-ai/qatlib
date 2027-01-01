/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ClockBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A necessary spectral condition for efficient common-clock search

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
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral
variable {E f : V → ℝ} {S D : Finset V}
variable {Y : V → EuclideanSpace ℂ V}

/-- A fixed positive fraction of successful amplitudes at a common
square-root time forces a positive fraction of local approximate
eigenvectors at a single energy. The driver can be any Hermitian
matrix and the common input any unit vector. -/
theorem Budget.necessary (h : Budget C ε a d p r b)
    (hm : 0 < M) (hn : (Fintype.card V:ℝ) = M^2)
    (hh : H.IsHermitian) (hx : ‖s‖ = 1) (ht : 0 ≤ T) (hc : T ≤ C*M)
    (hs : 0 < σ) (hd : 0 < Δ) (hl : d/M^2 ≤ (ε/2)^2)
    (hu : 8 ≤ p*ε*σ*M) (hv : σ ≤ b*Δ) (hw : 1 ≤ b*Δ*M)
    (hf : a*M^2 ≤ S.card) (he : ∀ i ∈ S, ε ≤ ‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖) :
    ∃ (e : ℝ) (D : Finset V), D ⊆ S ∧ b*M^2 < D.card ∧
      ∀ i ∈ D, Localized H i e (σ+Δ) ((ε/16*r)^2) := by
  have ha := h.fraction
  have hp := h.scale
  have hε := h.amplitude
  have hr := h.mass
  have h₁ : 2*(C+1)*M^2 ≤ d*(S.card:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right h.trim (sq_nonneg M),
      mul_le_mul_of_nonneg_left hf h.source.le]
  obtain ⟨D,hD,hcD,hg⟩ := light_sites hh hx ht hm hc h.source hε hl S h₁
  have h₂ : 0 < (D.card:ℝ) := by linarith [show 0 < a*M^2 by positivity]
  have h₃ : (D.card:ℝ) ≤ M^2 := (Nat.cast_le.mpr (Finset.card_le_univ D)).trans_eq hn
  have h₄ := h.room hm hd hs.le hv hw (hf.trans hcD) h₃
  have h₅ (i : V) (hi : i ∈ D) :
      ∃ e, Localized H i e σ ((ε/16*r)^2) ∧ Coherent H s i T e σ (ε/16*r) :=
    site_witness hh hx ht hε (mul_pos hp hm) hs hr (h.allowance hm hc hs hu)
      (hg i hi).1 (light_change (he i (hD hi)) (hg i hi).2)
  obtain ⟨e,F,hF,hb,hk⟩ := local_cluster hh hx h₅ (by positivity) hd.le hm.le hn.le h₂ h₄
  exact ⟨e,F,hF.trans hD,hb,hk⟩

/-- A form with a single free spectral scale Δ and no adjustable
parameters left in the inequalities on the driver. -/
theorem common_energy (hc : 0 < C) (he : 0 < ε) (ha : 0 < a) :
    ∃ (b q K : ℝ), 0 < b ∧ 0 < q ∧ 0 < K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V)
      (S : Finset V) (T M Δ : ℝ), H.IsHermitian → ‖s‖ = 1 →
      0 ≤ T → T ≤ C*M → 0 < M → (Fintype.card V:ℝ) = M^2 → 0 < Δ →
      K ≤ M → K ≤ Δ*M → a*M^2 ≤ S.card →
      (∀ i ∈ S, ε ≤ ‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖) →
      ∃ (e : ℝ) (D : Finset V), D ⊆ S ∧ b*M^2 < D.card ∧
        ∀ i ∈ D, Localized H i e Δ q := by
  obtain ⟨d,p,r,b,h⟩ := budgets hc he ha
  have hp := h.scale
  have hb := h.cluster
  have hr := h.mass
  have hu := h.source
  let k := min 1 b
  have hk : 0 < k := lt_min one_pos hb
  let K := 1 + d/(ε/2)^2 + 16/(p*ε*k) + 2/b
  have hK : 0 < K := by unfold K; positivity
  refine ⟨b,(ε/16*r)^2,K,hb,by positivity,hK,?_⟩
  intro V _ _ H s S T M Δ hh hx ht ht' hm hn hd hl hv hf hy
  have h₁ : d/M^2 ≤ (ε/2)^2 := by
    have hg : d/(ε/2)^2 ≤ M := le_trans (by
      unfold K
      linarith [show 0 < 16/(p*ε*k) by positivity,show 0 < 2/b by positivity]) hl
    have h₀ : 1 ≤ M := le_trans (by
      unfold K
      linarith [show 0 < d/(ε/2)^2 by positivity,show 0 < 16/(p*ε*k) by positivity,
        show 0 < 2/b by positivity]) hl
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ (by positivity)]
    exact hg.trans (by nlinarith)
  have h₂ : 8 ≤ p*ε*(k*Δ/2)*M := by
    have hg : 16/(p*ε*k) ≤ Δ*M := le_trans (by
      unfold K
      linarith [show 0 < d/(ε/2)^2 by positivity,show 0 < 2/b by positivity]) hv
    rw [div_le_iff₀ (by positivity)] at hg
    linarith
  have h₃ : 1 ≤ b*(Δ/2)*M := by
    have hg : 2/b ≤ Δ*M := le_trans (by
      unfold K
      linarith [show 0 < d/(ε/2)^2 by positivity,show 0 < 16/(p*ε*k) by positivity]) hv
    rw [div_le_iff₀ hb] at hg
    linarith
  have h₄ : k*Δ/2 ≤ b*(Δ/2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  obtain ⟨e,D,hD,hcD,hg⟩ := h.necessary hm hn hh hx ht ht' (by positivity)
    (half_pos hd) h₁ h₂ h₄ h₃ hf hy
  refine ⟨e,D,hD,hcD,?_⟩
  intro i hi
  obtain ⟨z,hz,he'⟩ := hg i hi
  have h₅ : k*Δ/2+Δ/2 ≤ Δ := by
    linarith [mul_le_of_le_one_left hd.le (show k ≤ 1 from min_le_left _ _)]
  exact ⟨z,⟨hz.1,hz.2.trans h₅⟩,he'⟩

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
