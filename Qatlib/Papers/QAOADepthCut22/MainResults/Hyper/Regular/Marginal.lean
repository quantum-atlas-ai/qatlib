/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Reach
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Clause

@[expose] public section

/-!
# Joint readout away from a small edit

The complete Born law on any unedited exterior is preserved, even
for events involving all the exterior spins at once. The proof
uses the path cancellation for an arbitrary set of readout sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Definitions Message Circuit

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
variable {p : ℕ} (β γ : Fin p → ℝ) (D : ℕ)
variable (H : E → Finset V) (J : E → Bool)

/-- A real readout can ignore all sites outside its measured set. -/
def reads (S : V → Prop) (O : (V → Bool) → ℝ) : Prop :=
  ∀ x y, (∀ v, S v → y v = x v) → O y = O x

variable [DecidableEq E]

/-- Terms distant from the entire readout can be deleted from the
phase. The weight of every unmeasured path is still included. -/
theorem local_mean (S : V → Prop) (O : (V → Bool) → ℝ) (ho : reads S O)
    (R : Finset E) (hr : 0 < p → ∀ e ∉ R, ∀ u ∈ vertices H e (p-1), ¬S u) :
    (↑(∑ x, probability β γ (cost H J D) x * O x) : ℂ) =
      integral β (fun z => (∏ e ∈ R, edgePhase H J γ D e z) *
        (O (slice z (middle p)) : ℂ)) := by
  have hp (A : Finset E) : PeakInvariant (together H) S
      (fun z => (∏ e ∈ A, edgePhase H J γ D e z) * (O (slice z (middle p)) : ℂ)) := by
    intro z v hv _ hm
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) (congrArg _ (ho _ _ ?_))
    · rw [edgePhase,angle_switch H γ z v hm e]
      rfl
    · intro u hu
      simp only [slice,switchSite,Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))]
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [← expectation_born,path_sum]
  simp only [full_phase]
  apply local_sum_eq β (hp Finset.univ) (hp R)
  intro z hz
  refine congrArg (· * _) (Finset.prod_subset (Finset.subset_univ R) (fun e _ he => ?_)).symm
  have ha : angle H γ e z = 0 := by
    rw [angle_pairs]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ht (v) (hv : v ∈ H e) : T (z v) ≤ i.val := by
      by_contra hn
      have hpos := lt_of_not_ge hn
      have hnear := positive_near hz ((Nat.zero_le _).trans_lt hpos) (d := p-1) (by omega)
      obtain ⟨u,hu,hs⟩ := reaches H e (t := 0) (by rwa [root_vertices]) hnear
      rw [zero_add] at hu
      exact hr (by omega) e he u hu hs
    rw [parity_matched H e z i ht,sub_self,mul_zero]
  simp [edgePhase,ha,signedKernel]

variable (H' : E → Finset V) (J' : E → Bool) (C : Finset E)

/-- Equalities outside C suffice. Changes on C can alter both the
incident sites and the coupling signs. -/
theorem exterior_mean (h : ∀ e ∉ C, H e = H' e ∧ J e = J' e)
    (O : (V → Bool) → ℝ) (ho : reads (fun v => v ∉ affected H H' p C) O) :
    ∑ x, probability β γ (cost H J D) x * O x =
      ∑ x, probability β γ (cost H' J' D) x * O x := by
  apply Complex.ofReal_inj.mp
  have hmem (hpos : 0 < p) (A : E → Finset V) (e : E) (he : e ∉ Cᶜ)
      (u : V) (hu : u ∈ vertices A e (p-1)) :
      u ∈ C.biUnion (fun a => vertices A a p) := by
    have hu' := vertices_mono A e _ hu
    rw [Nat.sub_add_cancel hpos] at hu'
    exact Finset.mem_biUnion.mpr ⟨e,by simpa using he,hu'⟩
  rw [local_mean β γ D H J _ O ho Cᶜ (fun hp e he u hu hn =>
      hn (Finset.mem_union.mpr (Or.inl (hmem hp H e he u hu)))),
    local_mean β γ D H' J' _ O ho Cᶜ (fun hp e he u hu hn =>
      hn (Finset.mem_union.mpr (Or.inr (hmem hp H' e he u hu))))]
  congr 1
  funext z
  refine congrArg (· * _) (Finset.prod_congr rfl fun e he => ?_)
  obtain ⟨ha,hj⟩ := h e (Finset.mem_compl.mp he)
  simp only [edgePhase,angle,ha,hj]

/-- Equality on the exterior is equality of the full joint marginals,
stated for every event measurable on that exterior. -/
theorem exterior_mass (h : ∀ e ∉ C, H e = H' e ∧ J e = J' e)
    (A : Finset (V → Bool))
    (ha : ∀ x y, (∀ v ∉ affected H H' p C, y v = x v) → (y ∈ A ↔ x ∈ A)) :
    ∑ x ∈ A, probability β γ (cost H J D) x =
      ∑ x ∈ A, probability β γ (cost H' J' D) x := by
  have he := exterior_mean β γ D H J H' J' C h (fun x => if x ∈ A then 1 else 0)
    (fun x y hxy => by simp only [ha x y hxy])
  simpa only [mul_ite,mul_one,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter] using he

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
