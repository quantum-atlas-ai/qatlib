/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PlacementKernel

@[expose] public section

/-!
# Finite stabilization of the infinite-degree recursion

An entry above the diagonal in column s uses only histories of
level at most s (zero-based). An exponent at level t only inspects
strictly earlier columns. These two cutoffs give a finite stopping
time without assuming a fixed point or a convergence rate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- Agreement of the strict upper triangles to a column cutoff. -/
def agrees (t : ℕ) (M N : Fin p → Fin p → ℂ) : Prop :=
  ∀ r s, r < s → s.val < t → M r s = N r s

variable {M N : Fin p → Fin p → ℂ} {t m n : ℕ} (β γ : Fin p → ℝ)

theorem coupling_zero {a : Bits p} {s : Fin p} (h : T a ≤ s.val)
    (M : Fin p → Fin p → ℂ) (r : Fin p) : coupling γ a M r s = 0 := by
  simp only [coupling,matched a h,sub_self,mul_zero]

theorem exponent_agree (h : agrees t M N) {a : Bits p} (ha : T a ≤ t) :
    exponent γ a M = exponent γ a N := by
  unfold exponent
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r hr => ?_
  rcases lt_or_ge s.val t with hs | hs
  · simp only [coupling,h r s (Finset.mem_filter.mp hr).2 hs]
  · rw [coupling_zero γ (ha.trans hs),coupling_zero γ (ha.trans hs)]


theorem H_agree (h : agrees t (upper (G β γ m)) (upper (G β γ n)))
    {a : Bits p} (ha : T a ≤ t) : H β γ (m+1) a = H β γ (n+1) a := by
  rw [triangular_message,triangular_message,exponent_agree γ h ha]

/-- Once a column can be placed its value never changes. Column zero
has no entry above the diagonal. -/
theorem stable (t : ℕ) (hm : t ≤ m+1) (hn : t ≤ n+1) :
    agrees t (upper (G β γ m)) (upper (G β γ n)) := by
  induction t generalizing m n with
  | zero => exact fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ t ih =>
    intro r s hrs hs
    have hr : r.val < s.val := hrs
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hi := ih (m := u) (n := v) (by omega) (by omega)
    unfold upper
    rw [G_restrict β γ (u+1) hrs (Or.inl rfl),G_restrict β γ (v+1) hrs (Or.inl rfl)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h : T a ≤ t := (Finset.mem_filter.mp ha).2.trans (Nat.lt_succ_iff.mp hs)
    rw [weight,weight,H_agree β γ hi h]

theorem H_stable {a : Bits p} (hm : T a ≤ m) (hn : T a ≤ n) :
    H β γ m a = H β γ n a := by
  by_cases h : T a = 0
  · have ha := (symmetric_iff a).mp h
    rw [H_symmetric β γ m ha,H_symmetric β γ n ha]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact H_agree β γ (stable β γ (T a) hm hn) le_rfl

/-- All entries, including the center row, stabilize after p steps. -/
theorem G_stable (hm : p ≤ m) (hn : p ≤ n) : G β γ m = G β γ n := by
  have hw : weight β γ m = weight β γ n := by
    funext a
    rw [weight,weight,H_stable β γ ((depth_bound a).trans hm) ((depth_bound a).trans hn)]
  rw [G_moment,G_moment,hw]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
