/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Causality

@[expose] public section

/-!
# A path sum restricted to the causal cone

Local maxima of positive level away from the readout cancel in
pairs. Therefore each positive level on a surviving history reaches
the readout along a strictly increasing sequence of levels. This
argument uses an arbitrary neighbour relation and readout set.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

open scoped Classical

variable {V : Type} {p : ℕ} {R : V → V → Prop} {read : V → Prop}

/-- Reach a measured vertex along at most the indicated number of
adjacencies. -/
def near (R : V → V → Prop) (read : V → Prop) : ℕ → V → Prop
  | 0, v => read v
  | k+1, v => read v ∨ ∃ u, R v u ∧ near R read k u

/-- Each step towards the readout increases the level, up to `p`. -/
theorem positive_near {z : V → Bits p} (h : ∀ v, propagates R read z v)
    {v : V} (hv : 0 < T (z v)) {d : ℕ} (hd : p ≤ T (z v) + d) : near R read d v := by
  induction d generalizing v with
  | zero =>
    rcases h v hv with hr | ⟨u,_,hu⟩
    · exact hr
    · have := depth_bound (z u)
      omega
  | succ d ih =>
    rw [near]
    rcases h v hv with hr | ⟨u,ha,hu⟩
    · exact Or.inl hr
    · exact Or.inr ⟨u,ha,ih (hv.trans hu) (by omega)⟩

/-- Sites at distance at least `p` in a surviving term have symmetric
paths, so interactions entirely among them have zero paired angle. -/
theorem outside_symmetric {z : V → Bits p} (h : ∀ v, propagates R read z v)
    {v : V} (hv : ¬near R read (p-1) v) : InB0 (z v) := by
  apply (symmetric_iff _).mp
  by_contra hn
  exact hv (positive_near h (Nat.pos_of_ne_zero hn) (by omega))

variable [DecidableEq V] [Fintype V] {F F' : (V → Bits p) → ℂ}

private theorem restrict_on (β : Fin p → ℝ) (h : PeakInvariant R read F) (s : Finset V) :
    ∑ z, (∏ u, f β (z u)) * F z =
      ∑ z with ∀ v ∈ s, propagates R read z v, (∏ u, f β (z u)) * F z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s _ ih =>
    let A := (Finset.univ : Finset (V → Bits p)).filter fun z => ∀ u ∈ s, propagates R read z u
    let g (z : V → Bits p) := (∏ u, f β (z u)) * F z
    have hb : ∑ z ∈ A with ¬propagates R read z v, g z = 0 := by
      refine Finset.sum_involution (fun z _ => switchSite v z) ?_ ?_ ?_ ?_
      · intro z hz
        have hh := (Finset.mem_filter.mp hz).2
        have ht : 0 < T (z v) := by
          by_contra hn
          exact hh (fun ht => (hn ht).elim)
        have hr : ¬read v := fun hv => hh (fun _ => Or.inl hv)
        have hu (u) (hu : R v u) : T (z u) ≤ T (z v) :=
          le_of_not_gt (fun hlt => hh (fun _ => Or.inr ⟨u,hu,hlt⟩))
        simp only [g,switchSite_weight β v ht,h z v hr ht hu,neg_mul,add_neg_cancel]
      · intro z _ _ he
        have hh := congrFun he v
        rw [switchSite,Function.update_self] at hh
        exact innerFlip_ne _ hh
      · intro z hz
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hz
        have h₃ := (Finset.mem_filter.mp h₁).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · simpa only [propagates,switchSite_level] using! h₃
        · simpa only [propagates,switchSite_level] using! h₂
      · exact fun z _ => switchSite_twice v z
    have hp := Finset.sum_filter_add_sum_filter_not A (fun z => propagates R read z v) g
    rw [hb,add_zero] at hp
    rw [ih]
    change ∑ z ∈ A, g z = _
    rw [← hp]
    simp only [A, Finset.filter_filter, Finset.forall_mem_insert, and_comm, g]

/-- Truncate the full joint history sum. No tree assumption or sign
restriction on the coefficients is needed. -/
theorem restrict_paths (β : Fin p → ℝ) (h : PeakInvariant R read F) :
    ∑ z, (∏ u, f β (z u)) * F z =
      ∑ z with ∀ v, propagates R read z v, (∏ u, f β (z u)) * F z := by
  simpa using! restrict_on β h Finset.univ

/-- Sufficient criterion for replacing the interactions by a smaller
set while retaining the exact readout. -/
theorem local_sum_eq (β : Fin p → ℝ) (h : PeakInvariant R read F)
    (h' : PeakInvariant R read F') (he : ∀ z, (∀ v, propagates R read z v) → F z = F' z) :
    ∑ z, (∏ u, f β (z u)) * F z = ∑ z, (∏ u, f β (z u)) * F' z := by
  rw [restrict_paths β h,restrict_paths β h']
  exact Finset.sum_congr rfl fun z hz => congrArg (_ * ·) (he z (Finset.mem_filter.mp hz).2)

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
