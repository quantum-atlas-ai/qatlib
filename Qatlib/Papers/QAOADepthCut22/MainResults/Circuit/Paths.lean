/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.History

@[expose] public section

/-!
# Pairing the bra and ket paths

The middle configuration is shared by both histories. The positive
coordinates come from the bra and the negative coordinates from the
ket. This is a bijective reindexing of complete basis sets, as in
arXiv:2110.14206v3, Eqs. (4.2)–(4.4).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

variable {V : Type} {p : ℕ}

/-- Read the register at one position of the site histories. -/
def slice (z : V → Bits p) (i : Pos p) : V → Bool := fun v => z v i

/-- A single final register and two lists of complete configurations
are equivalent to one length-`2p+1` path at every site. -/
def pathEquiv (V : Type) (p : ℕ) :
    (V → Bits p) ≃ (V → Bool) × (Fin p → V → Bool) × (Fin p → V → Bool) :=
  let tr : (V → Bits p) ≃ (Pos p → V → Bool) :=
    ⟨slice, fun a v i => a i v,fun _ => rfl,fun _ => rfl⟩
  tr.trans <| ((sites p).symm.arrowCongr (Equiv.refl (V → Bool))).trans <|
    (Equiv.piOptionEquivProd (β := fun _ => V → Bool)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))

theorem pathEquiv_apply (z : V → Bits p) :
    pathEquiv V p z = (slice z (middle p),fun r => slice z (left r),
      fun r => slice z (right r)) := rfl

theorem next_left (z : V → Bits p) (r : Fin p) :
    nextConfig (fun i => slice z (left i)) (slice z (middle p)) r = slice z (innerLeft r) := by
  rw [nextConfig]
  split <;> apply congrArg (slice z) <;> apply Fin.ext <;> simp [left,innerLeft,middle]
  omega

theorem next_right (z : V → Bits p) (r : Fin p) :
    nextConfig (fun i => slice z (right i)) (slice z (middle p)) r = slice z (innerRight r) := by
  rw [nextConfig]
  split <;> apply congrArg (slice z) <;> apply Fin.ext <;> simp [right,innerRight,middle] <;> omega

/-- Joint weight before evaluating the step kernels. -/
def amplitudePair [DecidableEq V] [Fintype V] (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ)
    (z : V → Bits p) : ℂ :=
  let x := slice z (middle p)
  star (plus V x * chain β γ c (fun r => slice z (left r)) x) *
    (plus V x * chain β γ c (fun r => slice z (right r)) x)

variable [DecidableEq V] [Fintype V]

/-- Eq. (4.2), using all `2p+1` resolutions rather than the single
example `p=2`. -/
theorem expectation_pairs (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (O : (V → Bool) → ℂ) :
    expectation β γ c O =
      ∑ z : V → Bits p, amplitudePair β γ c z * O (slice z (middle p)) := by
  let g (x : V → Bool) (a b : Fin p → V → Bool) :=
    star (plus V x * chain β γ c a x) * (plus V x * chain β γ c b x) * O x
  calc
    _ = ∑ x, ∑ a, ∑ b, g x a b := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [state_apply,star_sum,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum,Finset.sum_mul]
    _ = ∑ t : (V → Bool) × (Fin p → V → Bool) × (Fin p → V → Bool), g t.1 t.2.1 t.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      rw [← (pathEquiv V p).sum_comp]
      rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
