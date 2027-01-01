/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LayerSchedule
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact preparation of the uniform lattice state in d(n−1) nearest-neighbor layers

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


theorem release_pinned (s : Finset (Fin d)) (z : V n d) (a : ℂ) :
    ∃ L : List (EdgeLayer n d), L.length = #s * (n-1) ∧
      applyLayers L (pinned s z a) = fun _ => (flatEntry n : ℂ)^s.card * a := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨[],by simp,?_⟩
    funext x
    simp [applyLayers,pinned]
  | @insert i s hi ih =>
    obtain ⟨L,hl,he⟩ := release_axis hi z a
    obtain ⟨K,hk,hf⟩ := ih (flatEntry n * a)
    refine ⟨L ++ K,?_,?_⟩
    · rw [List.length_append,hl,hk,card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm]
    · rw [applyLayers_append,he,hf,card_insert_of_notMem hi,pow_succ,mul_assoc]

omit [NeZero n] in
theorem pinned_everywhere (z : V n d) : pinned univ z 1 = Ket z := by
  funext x
  simp only [pinned,Ket,mem_univ,forall_true_left,funext_iff]

theorem flat_vector (n d : ℕ) [NeZero n] :
    (fun _ : V n d => (flatEntry n : ℂ)^d * 1) = Uniform (V n d) := by
  have h : Real.sqrt ((n:ℝ)^d) = (Real.sqrt (n:ℝ))^d := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  funext x
  rw [Uniform,volume,Nat.cast_pow,h,flatEntry,mul_one,Complex.ofReal_inv,inv_pow,
    Complex.ofReal_pow]

/-- Section V, with a local operation counted as a parallel layer of
disjoint nearest-neighbor gates. The start may be any vertex, and the
instruction list has no dependence on which vertex will be marked. -/
theorem prepare_local (z : V n d) :
    ∃ L : List (EdgeLayer n d), L.length = d*(n-1) ∧
      (∀ e ∈ L, e.gate ∈ unitaryGroup (V n d) ℂ ∧
        ∀ x y, e.gate x y ≠ 0 →
          y = x ∨ ∃ i, y = x + step n i ∨ y = x - step n i) ∧
      applyLayers L (Ket z) = Uniform (V n d) := by
  obtain ⟨L,hl,hv⟩ := release_pinned univ z 1
  rw [card_univ,Fintype.card_fin] at hl hv
  rw [pinned_everywhere,flat_vector] at hv
  exact ⟨L,hl,fun e _ => ⟨e.unitary,fun _ _ he => e.local_support he⟩,hv⟩

/-- Evolving the prepared state gives exactly the signal used throughout
the runtime analysis. -/
theorem localized_readout (z : V n d) :
    ∃ L : List (EdgeLayer n d), L.length ≤ d*n ∧ ∀ γ t : ℝ, ∀ w : V n d,
      Inner (Ket w) (HamiltonianEvolution (H γ w) t *ᵥ applyLayers L (Ket z)) =
        signal γ w t := by
  obtain ⟨L,hl,_,hv⟩ := prepare_local z
  exact ⟨L,hl.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)),
    fun _ _ _ => by rw [hv,signal]⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
