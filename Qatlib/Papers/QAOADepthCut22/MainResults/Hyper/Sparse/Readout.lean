/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Saturated
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Clause
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The circuit contraction needs only the degrees before the boundary

This is the contraction of Regular.LocalTree with the degree condition
restricted to the sites at which an incoming message is actually
required. Fresh leaves at depth p may have degree one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular Definitions Message Circuit

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : E → Finset V} {r : E} {k D p t : ℕ}
variable (J : E → Bool) (β γ : Fin p → ℝ) (m : ℕ)
variable (T : TreeAt H r p) (ht : t < p)
include T ht

/-- The parent edge is the sole occupied slot at a newly reached site. -/
theorem full_slots (hd : full H r D p) {v : V} (hv : v ∈ front H r t) :
    (outward H r t v).card = D := by
  obtain ⟨e,he,hve⟩ := (mem_vertices H r).mp (Finset.mem_sdiff.mp hv).1
  have h : outward H r t v = (starAt H v).erase e := by
    ext f
    rw [outward,Finset.mem_sdiff,Finset.mem_erase,mem_starAt]
    exact ⟨fun h' => ⟨fun heq => h'.2 (heq ▸ he),h'.1⟩,
      fun h' => ⟨h'.2,fun hf => h'.1 (T.site ht.le hv hf h'.2 he hve)⟩⟩
  rw [h,Finset.card_erase_of_mem ((mem_starAt H).mpr hve),hd t ht v (Finset.mem_sdiff.mp hv).1,
    Nat.add_sub_cancel]

private theorem other_leaf {e a : E} (he : e ∈ branches H r t) (ha : a ∈ branches H r t)
    (hn : e ≠ a) :
    outside (children H r t e) (leaf H J r k β γ D t m a) := by
  intro z w hw
  have h (v) (hv : v ∈ H a) : w v = z v := hw v fun h' => hn (T.unique ht he ha h' hv)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v hv => ?_) ?_
  · exact congrArg _ (h v (Finset.mem_sdiff.mp hv).1)
  · rw [edgePhase,angle_congr H γ a h]
    rfl

variable [NeZero k] (hu : uniform H k)
include hu

private theorem sum_leaf {e : E} (he : e ∈ branches H r t) :
    ∃ u : Fin k ≃ children H r t e, ∀ z : V → Bits p,
      ∑ b : Paths p k, (∏ i, f β (b i)) * leaf H J r k β γ D t m e (put u z b) =
        contracted H r k β γ D t m e z := by
  obtain ⟨v,hv,hve⟩ := (mem_next H r).mp (Finset.mem_sdiff.mp he).1
  obtain ⟨hold,herase⟩ := T.partition ht he hv hve
  have hc : (children H r t e).card = k := by
    rw [herase,Finset.card_erase_of_mem hve,hu e,Nat.add_sub_cancel]
  let u := enumerate hc
  refine ⟨u,fun z => ?_⟩
  rw [contracted,hold,Finset.prod_singleton,incoming,← branch_cosine k β γ D (J e)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [leaf,edgePhase,angle_put H γ u e v hve herase,enumerate_prod u,
    weight,Finset.prod_mul_distrib,mul_assoc]
  simp only [put_at]

variable [Fintype V] (hd : full H r D p)
include hd

private theorem one_round :
    integral β (partialValue H J r k β γ D (t+1) m) =
    integral β (partialValue H J r k β γ D t (m+1)) := by
  have h₁ (z : V → Bits p) :
      partialValue H J r k β γ D (t+1) m z =
        retained H J γ D r (edges H r t) z *
        ∏ e ∈ branches H r t, leaf H J r k β γ D t m e z := by
    rw [partialValue,children_union,Finset.prod_biUnion (T.blocks ht)]
    unfold retained leaf
    rw [← Finset.prod_sdiff (edges_mono H r hu t),Finset.prod_mul_distrib]
    unfold branches
    ring
  have h₂ (z : V → Bits p) :
      ∏ e ∈ branches H r t, contracted H r k β γ D t m e z =
      ∏ v ∈ front H r t, message k β γ D (m+1) (z v) := by
    rw [layer_union,Finset.prod_biUnion (T.parents ht)]
    refine Finset.prod_congr rfl fun v hv => ?_
    calc
      _ = ∏ _e ∈ outward H r t v, incoming k β γ D m (z v) := by
        refine Finset.prod_congr rfl fun e he => ?_
        have hp := T.partition ht (branch_mem hv he) (Finset.mem_sdiff.mp hv).1
          ((mem_starAt H).mp (Finset.mem_sdiff.mp he).1)
        rw [contracted,hp.1,Finset.prod_singleton]
      _ = _ := by rw [Finset.prod_const,full_slots T ht hd hv];rfl
  rw [show partialValue H J r k β γ D (t+1) m = _ from funext h₁]
  change _ = integral β (fun z => retained H J γ D r (edges H r t) z *
    ∏ v ∈ front H r t, message k β γ D (m+1) (z v))
  simp_rw [← h₂]
  exact integrate_layer (S := children H r t) (k := k) β (branches H r t)
    (fun e _ => retained_outside J γ D hu r t e)
    (fun _ he _ ha hn => other_leaf J β γ m T ht he ha hn)
    (fun i _ j _ _ => contracted_outside β γ D m j i)
    (fun _ he => sum_leaf J β γ m T ht hu he)

omit ht in
private theorem all_rounds (h : t ≤ p) :
    integral β (partialValue H J r k β γ D t m) =
    integral β (partialValue H J r k β γ D 0 (m+t)) := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [one_round J β γ m T h hu hd,ih (m+1) (by omega),show m+1+t=m+(t+1) by omega]

omit ht in
/-- Eq. (8.8) for a measured root with regular interior degrees.
No degree assumption is made at the boundary or outside the ball. -/
theorem readout_coefficient :
    (Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) : ℂ) *
      (↑(∑ x, probability β γ (cost H J D) x * signedSpin H J r x) : ℂ) =
      finiteValue k β γ D := by
  have h : retained H J γ D r (edges H r p) =
      partialValue H J r k β γ D p 0 := by
    funext z
    simp [partialValue,message]
  rw [signed_sum,h,all_rounds J β γ 0 T hu hd le_rfl,zero_add,root_value J r β γ D hu,
    central_value]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
