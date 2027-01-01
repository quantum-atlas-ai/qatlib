/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Finite
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Mixture
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The geometry hypotheses on sparse Poisson samples

These concern separate two-instance laws at individual grid points.
The second bound is needed only at the fully independent endpoint.
No path law, algorithm, or local tree probability is included.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators ENNReal Classical

/-- The coupled overlap gap in the signed Poisson model at the
L+1 interpolation fractions with a fixed expected clause count. -/
def sparseGap (V : Type) [Fintype V] [DecidableEq V] (k L m : ℕ) (a b θ ε : ℝ) : Prop :=
  ∀ i ≤ L, mixture k (V := V) (fun f g => ¬avoids a b θ f g)
    ((L-i)*m) (i*m) ≤ ENNReal.ofReal ε

/-- The independent endpoint bound, stated separately because a
coupled forbidden interval alone does not rule out high overlap. -/
def sparseEnd (V : Type) [Fintype V] [DecidableEq V] (k L m : ℕ) (a θ ε : ℝ) : Prop :=
  mixture k (V := V) (fun f g => ¬separated a θ f g) 0 (L*m) ≤ ENNReal.ofReal ε

variable {V : Type} [Fintype V] [DecidableEq V] {k L m : ℕ} {a b θ ε : ℝ}

/-- At the last step both geometric properties are required on the
same pair. No independence between these events is assumed. -/
theorem endpoint_union (k L m : ℕ) (a b θ : ℝ) :
    slice k (violates (V := V) a b θ L L) 0 (L*m) (L*m) ≤
      slice k (V := V) (fun f g => ¬avoids a b θ f g) 0 (L*m) (L*m) +
      slice k (V := V) (fun f g => ¬separated a θ f g) 0 (L*m) (L*m) := by
  unfold slice
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun x _ =>
    Finset.expect_le_expect fun y _ => ?_
  let f := evaluate z + evaluate x
  let g := evaluate z + evaluate y
  change flag (violates a b θ L L f g) ≤ flag (¬avoids a b θ f g) + flag (¬separated a θ f g)
  by_cases h : avoids a b θ f g <;> by_cases h' : separated a θ f g <;>
    simp [flag,violates,meets,h,h']

/-- Conditioning the original count law pays at most a cubic
polynomial factor for any grid point. -/
theorem coupled (he : 0 ≤ ε) (hg : sparseGap V k L m a b θ ε)
    (hend : sparseEnd V k L m a θ ε)
    (hs : 2 * penalty (L*m) ^ 3 * ε ≤ tolerance L) :
    conditional V k L m a b θ := by
  intro i hi
  have h := conditioned he (Nat.mul_le_mul_right m (Nat.sub_le L i))
    (Nat.mul_le_mul_right m hi) (hg i hi)
  by_cases hi' : i = L
  · subst i
    have e := conditioned he (Nat.zero_le _) (le_refl (L*m)) hend
    simp only [Nat.sub_self,zero_mul] at h ⊢
    exact (endpoint_union _ _ _ _ _ _).trans (by linarith only [h,e,hs])
  · have heq : violates (V := V) a b θ L i = fun f g => ¬avoids a b θ f g := by
      funext f g
      simp [violates,meets,hi']
    rw [heq]
    have hn := slice_nonneg k (V := V) (fun f g => ¬avoids a b θ f g)
      ((L-i)*m) (i*m) (i*m)
    linarith only [h,hn,hs]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
