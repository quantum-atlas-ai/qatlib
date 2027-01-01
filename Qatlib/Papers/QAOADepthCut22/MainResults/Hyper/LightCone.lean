/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.EdgeFactors
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cancellation

@[expose] public section

/-!
# Which hyperedges can affect a local readout?

The local-maximum cancellation for paths is valid for a product
of arbitrarily many spins. After p layers, the readout depends
only on the p successive expansions of the chosen hyperedge.
This step needs no girth or regularity condition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message Circuit

variable {V E : Type} {p : ℕ} (H : E → Finset V) (J : E → Bool) (γ : Fin p → ℝ)

/-- Sites related by a common hyperedge. -/
def together (v u : V) : Prop := ∃ e, v ∈ H e ∧ u ∈ H e

/-- The signed angle is a sum of differences of hyperedge parities. -/
theorem angle_pairs (e : E) (z : V → Bits p) :
    angle H γ e z = ∑ i, γ i *
      (parity (H e) (fun v => z v (left i)) - parity (H e) (fun v => z v (right i))) := by
  rw [angle,sum_sites,center_angle,zero_mul,zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [(angles γ i).1,(angles γ i).2,neg_mul,mul_sub,sub_eq_add_neg]

/-- Levels below a given position give identical parities there. -/
theorem parity_matched (e : E) (z : V → Bits p) (i : Fin p)
    (h : ∀ u ∈ H e, T (z u) ≤ i.val) :
    parity (H e) (fun v => z v (left i)) = parity (H e) (fun v => z v (right i)) :=
  Finset.prod_congr rfl fun v hv => congrArg spin (matched (z v) (h v hv))

variable [DecidableEq V]

/-- At a local level maximum, switching the inner coordinates at
one vertex cannot change any incident hyperedge angle. -/
theorem angle_switch (z : V → Bits p) (v : V)
    (hm : ∀ u, together H v u → T (z u) ≤ T (z v)) (e : E) :
    angle H γ e (switchSite v z) = angle H γ e z := by
  by_cases hv : v ∈ H e
  · rw [angle_pairs,angle_pairs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < T (z v)
    · have hl : (fun u => switchSite v z u (left i)) = (fun u => z u (left i)) := by
        funext u
        by_cases he : u = v <;> simp [switchSite,he,innerFlip,prime_left,hi]
      have hr : (fun u => switchSite v z u (right i)) = (fun u => z u (right i)) := by
        funext u
        by_cases he : u = v <;> simp [switchSite,he,innerFlip,prime_right,hi]
      rw [hl,hr]
    · have ht (u) (hu : u ∈ H e) := (hm u ⟨e,hv,hu⟩).trans (le_of_not_gt hi)
      rw [parity_matched H e z i ht,parity_matched H e (switchSite v z) i
        (fun u hu => by rw [switchSite_level];exact ht u hu),sub_self,sub_self]
  · exact angle_congr H γ e fun u hu =>
      Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu)) _ _

/-- The product of retained phases and the readout meets the
hypothesis of the general path cancellation. -/
theorem peak_invariant (D : ℕ) (r : E) (R : Finset E) :
    PeakInvariant (together H) (fun v => v ∈ H r) (retained H J γ D r R) := by
  intro z v hv _ hm
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) ?_
  · rw [edgePhase,angle_switch H γ z v hm e]
    rfl
  · have hr : parity (H r) (fun u => switchSite v z u (middle p)) =
        parity (H r) (fun u => z u (middle p)) := by
      exact Finset.prod_congr rfl fun u hu => by
        simp only [switchSite,Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))]
    rw [observed,hr]
    rfl

variable [DecidableEq E] [Fintype E] (r : E)

/-- A site reached by a short chain of common hyperedges is in
the corresponding expansion. -/
theorem near_mem {t : ℕ} {v : V} (h : near (together H) (fun u => u ∈ H r) t v) :
    v ∈ vertices H r t := by
  induction t generalizing v with
  | zero => rw [root_vertices];exact h
  | succ t ih =>
    rw [near] at h
    rcases h with h|⟨u,⟨e,hv,hu⟩,hn⟩
    · exact vertices_mono H r _ (ih (by cases t <;> simp [near,h]))
    · exact (mem_vertices H r).mpr ⟨e,(mem_next H r).mpr ⟨u,ih hn,hu⟩,hv⟩

/-- On a surviving path, an edge beyond p expansions has zero
angle, including at p = 0. -/
theorem distant_angle {z : V → Bits p}
    (hz : ∀ v, propagates (together H) (fun u => u ∈ H r) z v)
    {e : E} (he : e ∉ edges H r p) : angle H γ e z = 0 := by
  rw [angle_pairs]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ht (u) (hu : u ∈ H e) : T (z u) ≤ i.val := by
    by_contra hn
    have hp := lt_of_not_ge hn
    have hn' := positive_near hz ((Nat.zero_le _).trans_lt hp) (d := p-1) (by omega)
    apply he
    have hh : p-1+1 = p := by omega
    have hmem := (mem_next H r (t := p-1)).mpr ⟨u,near_mem H r hn',hu⟩
    rwa [hh] at hmem
  rw [parity_matched H e z i ht,sub_self,mul_zero]

/-- Exact restriction of the path sum on the full register.
Even if all the outer sites are retained, phases entirely beyond
the last expansion may be omitted. -/
theorem truncate_hypergraph [Fintype V] (β : Fin p → ℝ) (D : ℕ) :
    integral β (retained H J γ D r Finset.univ) =
    integral β (retained H J γ D r (edges H r p)) := by
  apply local_sum_eq β (peak_invariant H J γ D r _) (peak_invariant H J γ D r _)
  intro z hz
  unfold retained
  congr 1
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_
  simp [edgePhase,distant_angle H γ r hz he,signedKernel]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
