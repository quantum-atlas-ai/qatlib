/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Modes
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical mixer in site coordinates

The mixer commutes with any fixed bit flip. Pulling one spin
through it gives a two-component rotation, diagonal in the sum
and difference coordinates with phases exp(∓2iβ).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Matrix Real Signed
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ} (β : ℝ) (ψ : Ket n)

/-- The physical mixer evolution. -/
def mixed : Ket n := evolve β (mixer (Site n)) *ᵥ ψ

private theorem mix_flip (m : Site n → Bool) :
    mixed β ψ ∘ flip m = mixed β (ψ ∘ flip m) := by
  funext x
  rw [Function.comp_apply,mixed,mixed,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  symm
  refine Fintype.sum_equiv (flip m) _ _ fun y => ?_
  rw [Function.comp_apply,evolve,mixer_entry,mixer_entry]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [flip,Equiv.coe_fn_mk]
  cases m v <;> simp [q]

/-- The mixer preserves global-complement symmetry. -/
theorem symmetric_mix (h : symmetric ψ) : symmetric (mixed β ψ) := by
  intro x
  have he : ψ ∘ flip (fun _ => true) = ψ := by
    funext y
    exact h y
  exact congrFun ((mix_flip β ψ (fun _ => true)).trans (congrArg (mixed β) he)) x

private theorem mix_segment (j : Site n) (m r : Site n → Bool)
    (h : ∀ x, flip m (toggle j x) = flip r x) :
    (fun x => (spin (x j):ℂ) * mixed β ψ (flip m x)) =
      mixed β (fun x => (spin (x j):ℂ) * ((cos (2*β):ℂ) * ψ (flip m x)
        - Complex.I * sin (2*β) * ψ (flip r x))) := by
  let U := evolve β (mixer (Site n))
  have he : U * Uᴴ = 1 := (evolve_unitary β mixer_hermitian).2
  calc
    _ = bitZ j *ᵥ (mixed β ψ ∘ flip m) := by
      funext x
      rw [bitZ,Matrix.mulVec_diagonal]
      rfl
    _ = U *ᵥ (pull U (bitZ j) *ᵥ (ψ ∘ flip m)) := by
      rw [mix_flip,pull]
      conv_rhs => rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,he,
        Matrix.one_mul,← Matrix.mulVec_mulVec]
      rfl
    _ = _ := by
      apply congrArg (fun y => U *ᵥ y)
      funext x
      rw [OneStep.spin_action,Function.comp_apply,Function.comp_apply,h]

private theorem pair_mix (j : Site n) :
    left j (mixed β ψ) + right j (mixed β ψ) =
      wave (-(2*β)) • mixed β (left j ψ + right j ψ) ∧
    left j (mixed β ψ) - right j (mixed β ψ) =
      wave (2*β) • mixed β (left j ψ - right j ψ) := by
  have hr (x) : flip (mask j) (toggle j x) = flip (prior j) x := by
    rw [← through,toggle_twice]
  unfold left right
  rw [mix_segment β ψ j _ _ (through j),mix_segment β ψ j _ _ hr]
  unfold mixed
  rw [← Matrix.mulVec_add,← Matrix.mulVec_sub,← Matrix.mulVec_smul,← Matrix.mulVec_smul]
  constructor
  · congr 1
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wave_trig,cos_neg,sin_neg,Complex.ofReal_neg]
    ring
  · congr 1
    funext x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,wave_trig]
    ring

/-- The site sum receives the mixer phase of the first response. -/
theorem siteP_mix (k : Site n) :
    siteP k (mixed β ψ) = wave (-(2*β)) • (evolve β (mixer (Site n)) *ᵥ siteP k ψ) :=
  transport k (fun j => (pair_mix β ψ j).1)

/-- The complementary site component receives its conjugate phase. -/
theorem siteQ_mix (k : Site n) :
    siteQ k (mixed β ψ) = star (wave (-(2*β))) • (evolve β (mixer (Site n)) *ᵥ siteQ k ψ) := by
  rw [← wave_neg,neg_neg]
  exact transport_scaled k _ (fun j => (pair_mix β ψ j).2)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
