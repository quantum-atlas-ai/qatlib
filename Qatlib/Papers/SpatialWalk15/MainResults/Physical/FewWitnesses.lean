/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ScaleMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform scarcity of common-energy witnesses for the original driver

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


omit [DecidableEq V] in
/-- Tally of membership in a fixed finite set of vertices. -/
theorem tally_mem (S : Finset V) : tally (fun i => i ∈ S) = S.card := by
  rw [tally_eq]
  simp

omit [DecidableEq V] in
/-- Tally as a filtered cardinality. -/
theorem tally_filter (P : V → Prop) [DecidablePred P] :
    tally P = ((Finset.univ.filter P).card:ℝ) := by
  rw [← tally_mem]
  simp

/-- Small exceptional set plus the common degree window. The bound holds
simultaneously over all energies and all rates outside the tiny regime. -/
theorem few_witnesses (hc : 0 < c) :
    ∀ᶠ m in atTop, ∀ (G : Sample m) (γ e : ℝ), Ready m G a → 1/4 ≤ |γ*degree m| →
      tally (fun i => Localized (driver G γ) i e (resolution m) c) < 2*a*nodes m := by
  filter_upwards [eventually_gt_atTop 0,
    width_limit.eventually_le_const (by norm_num : (0:ℝ)<1/2),depth_budget,
    few_modes (a := a) hc] with m hm hw hu hf
  intro G γ e hg hγ
  obtain ⟨B,K,hb,hd,hk,hK,hy⟩ := rescale_rate hm hw hγ
  have hp := hf G B (-e*K) K hd hK hg
  refine lt_of_le_of_lt (le_trans (tally_mono ?_) (tally_or
    (fun i => ¬ LocalTree G i (reach m)) (Compatible m G B (-e*K) K c))) ?_
  · intro i hi
    by_cases ht : LocalTree G i (reach m)
    · exact Or.inr (to_compatible hg ht hb hd hk hy hu hi)
    exact Or.inl ht
  · linarith [hg.exceptions]

/-- The physical amplitude starting at any one common vector. -/
def amplitude (G : SimpleGraph V) (γ T : ℝ) (ψ : EuclideanSpace ℂ V) (i : V) :=
  ‖⟪ket i,walk (driver G γ-mark i) T ψ⟫_ℂ‖

/-- The real square roots of the sample orders diverge. -/
theorem roots_limit : Tendsto (fun m => Real.sqrt (nodes m)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp nodes_limit)

/-- At most a small proportion can succeed at any common time
for an arbitrary common state and a rate bounded away from zero
in mean-degree units. -/
theorem fast_marks (hc : 0 < C) (he : 0 < ε) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop,
      ∀ (G : Sample m) (γ T : ℝ) (ψ : EuclideanSpace ℂ (Site m)),
        Ready m G b → 1/4 ≤ |γ*degree m| → ‖ψ‖ = 1 →
        0 ≤ T → T ≤ C*Real.sqrt (nodes m) →
        tally (fun i => ε ≤ amplitude G γ T ψ i) < a*nodes m := by
  obtain ⟨b,q,K,hb,hq,_,hf⟩ := common_energy hc he ha
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [few_witnesses (a := b/2) hq,roots_limit.eventually (eventually_ge_atTop K),
    scaled_resolution.eventually (eventually_ge_atTop K),eventually_gt_atTop 0]
    with m hm hl hs hm'
  intro G γ T ψ hg hγ hψ ht hu
  let S := Finset.univ.filter (fun i => ε ≤ amplitude G γ T ψ i)
  have hn := nodes_pos hm'
  have hr : Real.sqrt (nodes m)^2 = nodes m := Real.sq_sqrt (by positivity)
  have hd : 0 < resolution m := pow_pos (small_pos hm') _
  rw [tally_filter]
  by_contra! hx
  obtain ⟨e,D,_,hD,hz⟩ := hf (driver G γ) ψ S T (Real.sqrt (nodes m)) (resolution m)
    (driver_hermitian G γ) hψ ht hu (by positivity) (by rw [hr,Fintype.card_fin])
    hd hl hs (by rwa [hr]) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hy := (tally_mono (P := fun i => i ∈ D) hz).trans_lt (hm G γ e hg hγ)
  rw [tally_mem] at hy
  rw [hr] at hD
  linarith

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
