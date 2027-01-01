/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Marginal
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factorization on disjoint readout balls

The variables in one path sum can be resampled without affecting
the other. This yields an exact identity for two measured, real
observables of a single circuit on an arbitrary uniform instance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Definitions Message Circuit

variable {V E : Type} [DecidableEq V] [Fintype V] {p : ℕ}
variable (β : Fin p → ℝ)

/-- Two factors on disjoint sites separate in the path sum despite
the use of complex weights. -/
theorem separate_integral (S : Finset V) {F G : (V → Bits p) → ℂ}
    (hf : outside S F) (hg : ∀ z w, (∀ v ∈ S, w v = z v) → G w = G z) :
    integral β (fun z => F z * G z) = integral β F * integral β G := by
  let u : Fin S.card ≃ S := enumerate rfl
  have he (z : V → Bits p) :
      ∑ b : Paths p S.card, (∏ i, f β (b i)) * G (put u z b) = integral β G := by
    rw [← resample u β G]
    refine (integral_const (V := V) β _).symm.trans ?_
    congr 1
    funext w
    exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·)
      (hg _ _ fun v hv => by simp [put,hv])
  rw [integrate_one β u hf he]
  simp only [integral,← mul_assoc,← Finset.sum_mul]

variable [Fintype E] [DecidableEq E]
variable (γ : Fin p → ℝ) (D : ℕ) (H : E → Finset V) (J : E → Bool)

omit [Fintype V] in
private theorem touched (r : E) (hp : 0 < p) {e : E} {v : V}
    (hv : v ∈ vertices H e (p-1)) (hr : v ∈ H r) : e ∈ edges H r p := by
  have h := meeting H r (t := 0) (by rwa [root_vertices]) hv
  rwa [zero_add,Nat.sub_add_cancel hp] at h

private def block (r : E) (O : (V → Bool) → ℝ) (z : V → Bits p) :=
  (∏ e ∈ edges H r p, edgePhase H J γ D e z) * (O (slice z (middle p)) : ℂ)

omit [Fintype V] in
private theorem block_congr (r : E) {O : (V → Bool) → ℝ} (ho : reads (· ∈ H r) O)
    (z w : V → Bits p) (h : ∀ v ∈ vertices H r p, w v = z v) :
    block γ D H J r O w = block γ D H J r O z := by
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he => ?_) (congrArg _ (ho _ _ ?_))
  · rw [edgePhase,angle_congr H γ e (fun v hv => h v ((mem_vertices H r).mpr ⟨e,he,hv⟩))]
    rfl
  · intro v hv
    have hm (t : ℕ) : v ∈ vertices H r t := by
      induction t with
      | zero => rwa [root_vertices]
      | succ t ih => exact vertices_mono H r t ih
    simp only [slice,h v (hm p)]

private theorem mean_block (r : E) {O : (V → Bool) → ℝ} (ho : reads (· ∈ H r) O) :
    (↑(∑ x, probability β γ (cost H J D) x * O x) : ℂ) = integral β (block γ D H J r O) :=
  local_mean β γ D H J _ O ho _ (fun hp _ he _ hv hr => he (touched H r hp hv hr))

variable {H} {k : ℕ}

/-- The covariance of any two clause readouts vanishes once
their depth-p balls have disjoint site sets. -/
theorem separate (hu : uniform H k) (r s : E)
    (h : Disjoint (vertices H r p) (vertices H s p))
    {O P : (V → Bool) → ℝ} (ho : reads (· ∈ H r) O) (hp : reads (· ∈ H s) P) :
    ∑ x, probability β γ (cost H J D) x * (O x * P x) =
      (∑ x, probability β γ (cost H J D) x * O x) *
      (∑ x, probability β γ (cost H J D) x * P x) := by
  have hd : Disjoint (edges H r p) (edges H s p) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨v,hv⟩ : (H e).Nonempty := Finset.card_pos.mp (by rw [hu e];omega)
    exact Finset.disjoint_left.mp h ((mem_vertices H r).mpr ⟨e,he,hv⟩)
      ((mem_vertices H s).mpr ⟨e,he',hv⟩)
  have hj : reads (fun v => v ∈ H r ∨ v ∈ H s) (fun x => O x * P x) :=
    fun x y hxy => congrArg₂ (· * ·) (ho x y (fun v hv => hxy v (Or.inl hv)))
      (hp x y (fun v hv => hxy v (Or.inr hv)))
  have hn : 0 < p → ∀ e ∉ edges H r p ∪ edges H s p, ∀ v ∈ vertices H e (p-1),
      ¬(v ∈ H r ∨ v ∈ H s) := by
    intro hpos e he v hv hr
    exact he (Finset.mem_union.mpr (hr.imp (touched H r hpos hv) (touched H s hpos hv)))
  have hf : outside (vertices H s p) (block γ D H J r O) :=
    fun z w hw => block_congr γ D H J r ho z w fun v hv =>
      hw v fun hv' => Finset.disjoint_left.mp h hv hv'
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul,mean_block β γ D H J r ho,mean_block β γ D H J s hp,
    ← separate_integral β _ hf (block_congr γ D H J s hp),
    local_mean β γ D H J _ _ hj _ hn]
  congr 1
  funext z
  simp only [Finset.prod_union hd,Complex.ofReal_mul,block]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
