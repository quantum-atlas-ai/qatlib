/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Branches
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Conditional
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Layers
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factors on a labeled hypergraph

The path sum at a chosen root contains one signed readout and
one phase per retained edge. During the contraction each currently
exposed site also carries an incoming message.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {V E : Type} {k p : ℕ} (H : E → Finset V) (J : E → Bool)
variable (γ : Fin p → ℝ) (D : ℕ)

/-- Product of spins on the sites of a hyperedge, at one time. -/
def parity (S : Finset V) (x : V → Bool) : ℝ := ∏ v ∈ S, spin (x v)

/-- The angle associated with one hyperedge along a path. -/
def angle (e : E) (z : V → Bits p) : ℝ :=
  ∑ j, Gamma γ j * parity (H e) (fun v => z v j)

/-- One edge contribution to the phase in Eq. (8.11). -/
def edgePhase (e : E) (z : V → Bits p) :=
  signedKernel (J e) (angle H γ e z / Real.sqrt D)

/-- Signed product on the measured edge. -/
def observed (r : E) (z : V → Bits p) : ℂ :=
  (spin (J r) : ℂ) * (parity (H r) (fun v => z v (middle p)) : ℂ)

/-- Edge factors and signed observable for a specified subset of edges. -/
def retained (r : E) (R : Finset E) (z : V → Bits p) : ℂ :=
  (∏ e ∈ R, edgePhase H J γ D e z) * observed H J r z

/-- A hyperedge phase depends only on the paths of its sites. -/
theorem angle_congr (e : E) {z w : V → Bits p} (h : ∀ v ∈ H e, w v = z v) :
    angle H γ e w = angle H γ e z := by
  refine Finset.sum_congr rfl fun j _ => congrArg (Gamma γ j * ·) ?_
  exact Finset.prod_congr rfl fun v hv => by simp only [h v hv]

/-- The same locality for a product over any subset of edges. -/
theorem retained_congr (r : E) (R : Finset E) {z w : V → Bits p}
    (hr : ∀ v ∈ H r, w v = z v)
    (h : ∀ e ∈ R, ∀ v ∈ H e, w v = z v) :
    retained H J γ D r R w = retained H J γ D r R z := by
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he => ?_) ?_
  · rw [edgePhase,angle_congr H γ e (h e he)]
    rfl
  · unfold observed
    suffices he : parity (H r) (fun v => w v (middle p)) =
        parity (H r) (fun v => z v (middle p)) by rw [he]
    exact Finset.prod_congr rfl fun v hv => by simp only [hr v hv]

variable [DecidableEq V] {S : Finset V} (u : Fin k ≃ S)

/-- Spin products on a replaced block use the given path tuple. -/
theorem parity_put (z : V → Bits p) (b : Paths p k) (j : Pos p) :
    parity S (fun v => put u z b v j) = product b j := by
  rw [parity,enumerate_prod u]
  simp only [put_at,product]

/-- Insert an incoming path tuple under its actual parent. -/
theorem angle_put (e : E) (v : V) (hv : v ∈ H e) (hs : S = (H e).erase v)
    (z : V → Bits p) (b : Paths p k) :
    angle H γ e (put u z b) = attached γ (z v) b := by
  have hn : v ∉ S := by simp [hs]
  refine Finset.sum_congr rfl fun j _ => congrArg (Gamma γ j * ·) ?_
  rw [parity,← Finset.mul_prod_erase _ _ hv,← hs,put_out u hn]
  exact congrArg (spin (z v j) * ·) (parity_put u z b j)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
