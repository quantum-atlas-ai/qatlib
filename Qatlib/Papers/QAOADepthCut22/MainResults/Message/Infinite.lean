/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Finite
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.KernelLimit

@[expose] public section

/-!
# The large-degree limit of the path table

Pass from the normalized finite messages to Eq. (4.24) at any
fixed iteration. Reversal, sign invariance and the cancellation
of all positive levels are preserved by this limit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


open Filter Topology

variable (β γ : Fin p → ℝ)

/-- The exponential message given in Eq. (4.24). -/
def H : ℕ → Bits p → ℂ
  | 0, _ => 1
  | m+1, a => Complex.exp (-(1/2:ℂ) * ∑ b, f β b * H m b * (dot (Gamma γ) a b : ℂ)^2)

/-- The weights used for expectations in Eq. (4.28). -/
def weight (m : ℕ) (a : Bits p) := f β a * H β γ m a

/-- Existence of the limit in Eq. (4.19), with the explicit value. -/
theorem hd_limit (m : ℕ) (a : Bits p) :
    Tendsto (fun D : ℕ => HD β γ D m a) atTop (𝓝 (H β γ m a)) := by
  induction m generalizing a with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    rw [H]
    exact cosine_kernel_limit (fun D b => f β b * HD β γ D m b)
      (weight β γ m) (dot (Gamma γ) a) (fun b => (ih b).const_mul _) (fun D => hd_total β γ D m)

/-- Transfer the prime invariance using the actual finite messages. -/
theorem H_prime (m : ℕ) (a : Bits p) : H β γ m (prime a) = H β γ m a := by
  refine tendsto_nhds_unique (hd_limit β γ m (prime a)) ?_
  simpa only [hd_prime] using hd_limit β γ m a

theorem H_neg (m : ℕ) (a : Bits p) : H β γ m (fun j => !(a j)) = H β γ m a := by
  refine tendsto_nhds_unique (hd_limit β γ m (fun j => !(a j))) ?_
  simpa only [hd_neg] using hd_limit β γ m a

theorem H_symmetric (m : ℕ) {a : Bits p} (ha : InB0 a) : H β γ m a = 1 := by
  refine tendsto_nhds_unique (hd_limit β γ m a) ?_
  simp only [hd_symmetric β γ _ _ ha]
  exact tendsto_const_nhds

theorem H_reverse (m : ℕ) (a : Bits p) : H β γ m (rev a) = star (H β γ m a) := by
  refine tendsto_nhds_unique (hd_limit β γ m (rev a)) ?_
  simpa only [hd_reverse] using (hd_limit β γ m a).star

theorem weight_reverse (m : ℕ) (a : Bits p) :
    weight β γ m (rev a) = star (weight β γ m a) := by
  rw [weight,weight,reverse_weight,H_reverse,star_mul']

theorem weight_prime (m : ℕ) {a : Bits p} (ha : ¬ InB0 a) :
    weight β γ m (prime a) = -weight β γ m a := by
  rw [weight,weight,prime_weight β ha,H_prime,neg_mul]

theorem weight_total (m : ℕ) : ∑ a, weight β γ m a = 1 := by
  refine tendsto_nhds_unique (f := fun D : ℕ => ∑ a, f β a * HD β γ D m a)
    (tendsto_finsetSum _ (fun a _ => (hd_limit β γ m a).const_mul _)) ?_
  simp only [hd_total]
  exact tendsto_const_nhds

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
