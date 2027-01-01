/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.EdgeFactors
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eliminating the outermost hyperedges

Each signed phase and the incoming messages on its new sites
can be replaced by one cosine sum at its parent, even when
all the other retained phases are present. This proves the
local elimination used in Eqs. (8.12)–(8.15).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {p : ℕ}
variable (H : E → Finset V) (J : E → Bool) (r : E) (k : ℕ)
variable (β γ : Fin p → ℝ) (D t m : ℕ)

/-- The signed edge phase with the messages of its children. -/
def leaf (e : E) (z : V → Bits p) :=
  (∏ v ∈ children H r t e, message k β γ D m (z v)) * edgePhase H J γ D e z

/-- One of the D cosine sums at a parent site. -/
def incoming (a : Bits p) :=
  ∑ b : Paths p k, weight β (message k β γ D m) b *
    (Real.cos (attached γ a b / Real.sqrt D) : ℂ)

/-- The contracted factor, indexed by the actual old sites of e. -/
def contracted (e : E) (z : V → Bits p) :=
  ∏ v ∈ H e ∩ vertices H r t, incoming k β γ D m (z v)

variable {H r k t} {e a : E}

/-- Old factors do not inspect any site of a new block. -/
theorem retained_outside (hu : uniform H k) (r : E) (t : ℕ) (e : E) :
    outside (children H r t e) (retained H J γ D r (edges H r t)) := by
  have hr : r ∈ edges H r t := by
    induction t with
    | zero => simp [edges]
    | succ t ih => exact edges_mono H r hu t ih
  intro z w hw
  have hh (a) (ha : a ∈ edges H r t) (v) (hv : v ∈ H a) : w v = z v :=
    hw v fun h => (Finset.mem_sdiff.mp h).2 ((mem_vertices H r).mpr ⟨a,ha,hv⟩)
  exact retained_congr H J γ D r _ (hh r hr) hh

/-- A contracted factor only uses sites in the previous ball. -/
theorem contracted_outside (a e : E) :
    outside (children H r t e) (contracted H r k β γ D t m a) := by
  intro z w hw
  refine Finset.prod_congr rfl fun v hv => ?_
  exact congrArg _ (hw v fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hv).2)

variable (hu : uniform H k) (hg : largeGirth H p) (ht : t < p)
include hu hg ht

/-- A different leaf never sees a child of the chosen leaf. -/
theorem leaf_outside (he : e ∈ branches H r t) (ha : a ∈ branches H r t) (hn : e ≠ a) :
    outside (children H r t e) (leaf H J r k β γ D t m a) := by
  intro z w hw
  have h (v) (hv : v ∈ H a) : w v = z v :=
    hw v fun h' => hn (child_unique hu hg ht he h' (Finset.mem_sdiff.mp ha).1 hv)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v hv => ?_) ?_
  · exact congrArg _ (h v (Finset.mem_sdiff.mp hv).1)
  · rw [edgePhase,angle_congr H γ a h]
    rfl

variable [NeZero k]

/-- The conditional sum over the children of one particular edge
is independent of its sign and equals the local cosine factor. -/
theorem leaf_sum (he : e ∈ branches H r t)
    (u : Fin k ≃ children H r t e) (z : V → Bits p) :
    ∑ b : Paths p k, (∏ i, f β (b i)) * leaf H J r k β γ D t m e (put u z b) =
    contracted H r k β γ D t m e z := by
  obtain ⟨v,hv,hve⟩ := (mem_next H r).mp (Finset.mem_sdiff.mp he).1
  have hs := children_erase hu hg ht he hv hve
  rw [contracted,old_singleton hu hg ht he hv hve,Finset.prod_singleton,incoming,
    ← branch_cosine k β γ D (J e)]
  apply Finset.sum_congr rfl
  intro b _
  rw [leaf,edgePhase,angle_put H γ u e v hve hs,enumerate_prod u,
    weight,Finset.prod_mul_distrib,mul_assoc]
  simp only [put_at]

/-- Eliminate an entire layer of hyperedges in the joint path sum. -/
theorem contract_layer [Fintype V] (r : E) :
    integral β (fun z => retained H J γ D r (edges H r t) z *
      ∏ e ∈ branches H r t, leaf H J r k β γ D t m e z) =
    integral β (fun z => retained H J γ D r (edges H r t) z *
      ∏ e ∈ branches H r t, contracted H r k β γ D t m e z) := by
  exact integrate_layer (S := children H r t) (k := k) β (branches H r t)
    (fun e _ => retained_outside J γ D hu r t e)
    (fun _ he _ ha hn => leaf_outside J β γ D m hu hg ht he ha hn)
    (fun i _ j _ _ => contracted_outside β γ D m j i)
    (fun _ he => ⟨enumerate (children_card hu hg ht he),
      leaf_sum J β γ D m hu hg ht he _⟩)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
