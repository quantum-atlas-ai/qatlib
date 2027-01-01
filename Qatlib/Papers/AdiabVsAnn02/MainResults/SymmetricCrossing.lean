/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricEnds
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Existence of a balanced ground distribution

The sets of parameters admitting a ground state with a prescribed
weak sign of the imbalance are closed. They cover the connected
interval and contain opposite endpoints. A point in their intersection
has zero gap or a balanced ground eigenvector. No continuous choice of
eigenvectors is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Coherent Set
variable {n q : ℕ}

private theorem continuous_mean (q : ℕ) (v : ℝ × (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ))
    (hv : Continuous v) : Continuous (fun p => mean (v p) (symH q n p.1)) := by
  simp only [mean,mulVec,dotProduct,symH,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

private theorem closed_ground (q n : ℕ) :
    IsClosed {p : ℝ × (Fin (n+1) → ℝ) | Ground (symH q n p.1) p.2} := by
  simp only [Ground,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (continuous_mean q _ continuous_snd) (continuous_mean q _ continuous_const)

private theorem continuous_imbalance (n : ℕ) :
    Continuous (imbalance : (Fin (n+1) → ℝ) → ℝ) := by
  unfold imbalance
  apply continuous_finsetSum _ (fun i _ => ?_)
  by_cases h : i.val ≤ cut n <;> simp only [h,ite_true,ite_false] <;> fun_prop

private def side (q : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) :=
  {s : ℝ | s ∈ Icc (0:ℝ) 1 ∧ ∃ v, Ground (symH q n s) v ∧ f v ≤ 0}

private theorem side_closed (q : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f) :
    IsClosed (side q f) := by
  let V := Fin (n+1) → ℝ
  let K := {p : ℝ × V | p.1 ∈ Icc (0:ℝ) 1 ∧ Ground (symH q n p.1) p.2 ∧ f p.2 ≤ 0}
  have hk : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter ((closed_ground q n).inter
      (isClosed_le (hf.comp continuous_snd) continuous_const))
  have hc : IsCompact K := by
    have hb : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (fun _ : Fin (n+1) => (-1:ℝ)) (fun _ => 1)) :=
      isCompact_Icc.prod isCompact_Icc
    apply hb.of_isClosed_subset hk
    intro p hp
    exact ⟨hp.1,fun i => (abs_le.mp (component_bound hp.2.1.1 i)).1,
      fun i => (abs_le.mp (component_bound hp.2.1.1 i)).2⟩
  have he : side q f = Prod.fst '' K := by
    ext s
    constructor
    · rintro ⟨hs,v,hv,hf'⟩
      exact ⟨(s,v),⟨hs,hv,hf'⟩,rfl⟩
    · rintro ⟨⟨s,v⟩,⟨hs,hv,hf'⟩,rfl⟩
      exact ⟨hs,v,hv,hf'⟩
  rw [he]
  exact (hc.image continuous_fst).isClosed

/-- At a common parameter, two normalized minima witness the two
weak signs of the imbalance. They need not be different vectors. -/
theorem crossing (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    ∃ s ∈ Icc (0:ℝ) 1, (∃ v, Ground (symH q n s) v ∧ imbalance v ≤ 0) ∧
      (∃ v, Ground (symH q n s) v ∧ 0 ≤ imbalance v) := by
  let f := (imbalance : (Fin (n+1) → ℝ) → ℝ)
  have hc : Continuous f := continuous_imbalance _
  have hcover : Icc (0:ℝ) 1 ⊆ side q f ∪ side q (-f) := by
    intro s hs
    obtain ⟨v,hv,_⟩ := separated (symH_isHermitian q n s) (by rw [Fintype.card_fin]; omega)
    rcases le_total (f v) 0 with h|h
    · exact Or.inl ⟨hs,v,hv,h⟩
    · exact Or.inr ⟨hs,v,hv,neg_nonpos.mpr h⟩
  have h₀ : (Icc (0:ℝ) 1 ∩ side q f).Nonempty :=
    ⟨0,left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr zero_le_one,initial q hn⟩
  have h₁ : (Icc (0:ℝ) 1 ∩ side q (-f)).Nonempty := by
    obtain ⟨v,hv,he⟩ := terminal hq hn
    exact ⟨1,right_mem_Icc.mpr zero_le_one,right_mem_Icc.mpr zero_le_one,v,hv,
      neg_nonpos.mpr (zero_le_one.trans_eq he.symm)⟩
  obtain ⟨s,hs,ha,_,v,hv,hf⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (side_closed q f hc) (side_closed q (-f) hc.neg) hcover h₀ h₁
  exact ⟨s,hs,ha.2,v,hv,neg_nonpos.mp hf⟩

/-- At a crossing, the ordered gap is zero or there is a balanced
ground eigenvector with the Rayleigh bound for all orthogonal trials. -/
theorem balanced (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    ∃ s ∈ Icc (0:ℝ) 1, symGapAt q n s = 0 ∨
      ∃ u, Ground (symH q n s) u ∧ symH q n s *ᵥ u = mean u (symH q n s) • u ∧
        imbalance u = 0 ∧ ∀ v : Fin (n+1) → ℝ, (∑ i, (v i)^2) = 1 → u ⬝ᵥ v = 0 →
          symGapAt q n s ≤ mean v (symH q n s) - mean u (symH q n s) := by
  obtain ⟨s,hs,⟨x,hx,hx'⟩,y,hy,hy'⟩ := crossing hq hn
  refine ⟨s,hs,?_⟩
  rcases (lowTwoGapD_nonneg (symH q n s) (symH_isHermitian q n s)).eq_or_lt with h|h
  · exact Or.inl h.symm
  obtain ⟨u,hu,he,hm,ht⟩ := rigid (symH_isHermitian q n s) (by rw [Fintype.card_fin]; omega) h
  have hb (z) (hz : Ground (symH q n s) z) : imbalance u = imbalance z := by
    simp only [imbalance,hm z hz]
  exact Or.inr ⟨u,hu,he,le_antisymm ((hb x hx).trans_le hx') (hy'.trans_eq (hb y hy).symm),ht⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
