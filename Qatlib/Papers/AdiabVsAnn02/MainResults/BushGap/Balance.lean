/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Endpoints
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedRigidity
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricDecay
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A balanced ground state on the finite path of Eq. (49)

The two sets of parameters admitting ground vectors with opposite weak
signs are compact projections. Connectedness gives a common parameter.
The finite positive gap there makes the distribution independent of the
choice of normalized ground vector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Set

/-- The attained minimum is no greater than any gap on the path. -/
theorem minimum_le (n : ℕ) (d : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    bushLamGap n d ≤ bushLamGapAt n d s := by
  have hm : bushLamGapAt n d s ∈ bushLamGapAt n d '' Icc (0:ℝ) 1 := ⟨s,hs,rfl⟩
  refine csInf_le ?_ hm
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact lowTwoGapD_nonneg _ _

/-- Simplicity at a fixed point follows from the strictly positive
minimum for positive root strength. -/
theorem positive (n : ℕ) (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < bushLamGapAt n d s := (bush_positive n hd).trans_le (minimum_le n d hs)

private theorem continuous_mean (d : ℝ)
    {v : ℝ × (Site n → ℝ) → (Site n → ℝ)} (hv : Continuous v) :
    Continuous (fun p => mean (v p) (bushHLam n d p.1)) := by
  simp only [mean,mulVec,dotProduct,bushHLam,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

private theorem closed_ground (n : ℕ) (d : ℝ) :
    IsClosed {p : ℝ × (Site n → ℝ) | Ground (bushHLam n d p.1) p.2} := by
  simp only [Ground,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (continuous_mean d continuous_snd) (continuous_mean d continuous_const)

private def side (d : ℝ) (f : (Site n → ℝ) → ℝ) :=
  {s : ℝ | s ∈ Icc (0:ℝ) 1 ∧ ∃ v, Ground (bushHLam n d s) v ∧ f v ≤ 0}

private theorem closed_side (d : ℝ) (f : (Site n → ℝ) → ℝ) (hf : Continuous f) :
    IsClosed (side d f) := by
  let K := {p : ℝ × (Site n → ℝ) | p.1 ∈ Icc (0:ℝ) 1 ∧
    Ground (bushHLam n d p.1) p.2 ∧ f p.2 ≤ 0}
  have hk : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter ((closed_ground n d).inter
      (isClosed_le (hf.comp continuous_snd) continuous_const))
  have hc : IsCompact K := by
    have hb : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (fun _ : Site n => (-1:ℝ)) (fun _ => 1)) :=
      isCompact_Icc.prod isCompact_Icc
    apply hb.of_isClosed_subset hk
    intro p hp
    exact ⟨hp.1,fun i => (abs_le.mp (component_bound hp.2.1.1 i)).1,
      fun i => (abs_le.mp (component_bound hp.2.1.1 i)).2⟩
  have he : side d f = Prod.fst '' K := by
    ext s
    constructor
    · rintro ⟨hs,v,hv,hf'⟩
      exact ⟨(s,v),⟨hs,hv,hf'⟩,rfl⟩
    · rintro ⟨⟨s,v⟩,⟨hs,hv,hf'⟩,rfl⟩
      exact ⟨hs,v,hv,hf'⟩
  rw [he]
  exact (hc.image continuous_fst).isClosed

/-- There is a parameter of the actual field path at which exactly
half of the ground distribution lies on either side of the given cut. -/
theorem balance_point (hd : 0 < d) {k : ℕ} (hl : n ≤ 2*k) (hr : k < n) :
    ∃ s ∈ Ico (0:ℝ) 1, ∃ u, Ground (bushHLam n d s) u ∧
      bushHLam n d s *ᵥ u = mean u (bushHLam n d s) • u ∧ diff k u = 0 ∧
      ∀ v : Site n → ℝ, (∑ z, (v z)^2) = 1 → u ⬝ᵥ v = 0 →
        bushLamGapAt n d s ≤ mean v (bushHLam n d s) - mean u (bushHLam n d s) := by
  let f := (diff k : (Site n → ℝ) → ℝ)
  have hf : Continuous f := by
    unfold f diff
    apply continuous_finsetSum _ (fun i _ => ?_)
    by_cases h : i.2.val ≤ k <;> simp only [h,ite_true,ite_false] <;> fun_prop
  have hc : Icc (0:ℝ) 1 ⊆ side d f ∪ side d (-f) := by
    intro t ht
    obtain ⟨v,hv,_⟩ := separated (bushHLam_isHermitian n d t) (size n)
    rcases le_total (f v) 0 with h|h
    · exact Or.inl ⟨ht,v,hv,h⟩
    · exact Or.inr ⟨ht,v,hv,neg_nonpos.mpr h⟩
  have ha : (Icc (0:ℝ) 1 ∩ side d f).Nonempty :=
    ⟨1,right_mem_Icc.mpr zero_le_one,right_mem_Icc.mpr zero_le_one,finish n,
      finish_ground n d,(finish_side hr).le.trans (by norm_num)⟩
  have hb : (Icc (0:ℝ) 1 ∩ side d (-f)).Nonempty :=
    ⟨0,left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr zero_le_one,uniform n,
      uniform_ground n hd.le,neg_nonpos.mpr (uniform_side hl)⟩
  obtain ⟨s,hs,⟨_,x,hx,h₁⟩,_,y,hy,h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (closed_side d f hf) (closed_side d (-f) hf.neg) hc ha hb
  obtain ⟨u,hu,he,hm,ht⟩ := rigid (bushHLam_isHermitian n d s) (size n) (positive n hd hs)
  have hh (v) (hv : Ground (bushHLam n d s) v) : diff k u = f v := by
    simp only [f,diff,hm v hv]
  have hbal := le_antisymm ((hh x hx).trans_le h₁)
    ((neg_nonpos.mp h₂).trans_eq (hh y hy).symm)
  have hlast : s ≠ 1 := by
    intro eq
    subst s
    have hf' := hh (finish n) (finish_ground n d)
    unfold f at hf'
    rw [finish_side hr,hbal] at hf'
    norm_num at hf'
  exact ⟨s,⟨hs.1,hs.2.lt_of_ne hlast⟩,u,hu,he,hbal,ht⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
