/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.GridMatching
public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PeriodFour
public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.MatchingEnergy
public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PhysicalScales
public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.DenseOverlap

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators
namespace QatlibTests.SCWFOriginalPhysicalConfidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PeriodFour
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.DenseOverlap
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.MatchingEnergy
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.SpinorSampling.Model.ConfidenceWeakSpin
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk

/-- The original periodic-grid dense witness separates the complete phase-sensitive loss by more than twice the original estimation tolerance. -/
theorem original_dense_loss_separation (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (j : Fin d) :
    2*(N : ℝ)^2<spinorDiscreteLoss
      (real0 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (imag0 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (real1 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (imag1 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (fun _ _ => 0) (periodicUnitShift d N) (2*Real.pi/N) 1 N := by
  have hb := original_weak_excitation N hN
  have hh : 2*Real.pi/(N : ℝ)≠0 := div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by exact_mod_cast NeZero.ne N)
  rw [field_full_loss d N h4 j _ hb.1 (by linarith [hb.2]) _ _ hh]
  exact original_dense_loss_gap N hN

/-- The same real dense witness meets every direction of the original public Bell promise. -/
theorem original_dense_bell_promise (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (j k : Fin d) :
    bellMean (real0 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (imag0 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (real1 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (imag1 (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)))
      (periodicDoubleShift d N k)≤256/((N : ℝ)^2) := by
  have hb := original_weak_excitation N hN
  rw [field_bell_mean d N h4 j k _ hb.1 (by linarith [hb.2])]
  split_ifs
  · calc
      _ ≤ 2*(128/((N : ℝ)^2)) := by nlinarith [sq_nonneg (128/((N : ℝ)^2))]
      _ = _ := by ring
  · positivity

/-- All complete original copies of the actual dense periodic-grid inputs obey the exact pure-state fidelity formula, with no address measurement. -/
theorem original_dense_input_fidelity (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (j : Fin d) (Q : ℕ) :
    (Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot
      (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
        (encodedCopies (fun _x : Fin d → Fin N => weakSpin (128/((N : ℝ)^2)) 1) Q))
      (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
        (encodedCopies (fun x => weakSpin (128/((N : ℝ)^2)) (field d N h4 j x)) Q)))^2=
          (1-128/((N : ℝ)^2))^(2*Q) := by
  have hb := original_weak_excitation N hN
  exact dense_full_fidelity _ _ hb.1 (by linarith [hb.2]) (fun _ => sign4_unit _) (field_sum_zero d N h4 j) Q

/-- The actual graph coordinate bound is supplied internally from the original Bell edges and pair labels. -/
theorem actual_spin_coordinate_bound {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {d : ℕ} (b G : ℝ) (hb0 : 0≤b) (hb1 : b≤1) (hG : 0≤G)
    (τ : Fin d → Equiv.Perm (E × Bool)) (e : E) (κ ξ : E → Fin 4)
    (hκ : ∀ f,f≠e → κ f=ξ f) :
    |spinEnergy b G τ κ-spinEnergy b G τ ξ|≤8*(d : ℝ)*G*b/(Fintype.card (E × Bool) : ℝ) :=
  spinEnergy_coordinate_change b G hb0 hb1 hG τ e κ ξ hκ

/-- The unique original independent sign-pair prior has the actual two-sided spin concentration bound. -/
theorem actual_pair_prior_concentration (r d : ℕ) (hr : 0<r) (hd : 0<d)
    (b G η ρ : ℝ) (hb : 0<b) (hb1 : b≤1) (hG : 0<G) (hη : 0<η)
    (hlo : -1≤ρ) (hhi : ρ≤1) (τ : Fin d → Equiv.Perm (Fin r × Bool)) :
    (∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin 4 =>
      η/2≤|spinEnergy b G τ κ-(actualPairLaw r ρ hlo hhi).expect (spinEnergy b G τ)|),
      (actualPairLaw r ρ hlo hhi).prob κ)≤
      2*Real.exp (-(Fintype.card (Fin r × Bool) : ℝ)*η^2/(64*(d : ℝ)^2*G^2*b^2)) :=
  actual_spin_tail r d hr hd b G η ρ hb hb1 hG hη hlo hhi τ

/-- Every original confidence level in the collision regime pays the source's full bad-prior bound at the original physical scales. -/
theorem original_full_range_bad_prior (N d : ℕ) (M δ : ℝ) (hN : 256≤N) (hd : d=2 ∨ d=3)
    (hM : 0≤M) (hδ : 0<δ) (hmax : δ≤1/10) (hL : Real.log (1/δ)≤M/(N : ℝ)^2) :
    2*Real.exp (-(81/(262144*(d : ℝ)^2))*M)≤δ :=
  original_bad_prior_paid N d M δ hN hd hM hδ hmax hL

open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.GridMatching
open Qatlib.Concepts.SpinorSampling.NativeRecords.CountCohorts

/-- The original periodic graph and the unique actual sign-pair prior give exactly the source's spin mean. -/
theorem original_grid_spin_mean (d K : ℕ) [NeZero (K*4)] (hK : 1<K)
    (b G ρ : ℝ) (hb0 : 0≤b) (hb1 : b≤1) (hlo : -1≤ρ) (hhi : ρ≤1) :
    (∑ κ : ((Fin K × Bool) × (Fin d → Fin (K*4))) → Fin 4,
      pairedSignLaw ρ κ*spinEnergy b G (doubleGraph d K) κ)=
        G*b*(1-b)*((d+1 : ℕ)-ρ/2) :=
  original_spin_prior_mean d K hK b G ρ hb0 hb1 hlo hhi

/-- Exactly half the selected-axis edges share an original pair label; all transverse and other selected-axis edges use different variables. -/
theorem original_grid_exact_matching (d K : ℕ) [NeZero (K*4)] (hK : 1<K) (j : Fin (d+1))
    (a : ((Fin K × Bool) × (Fin d → Fin (K*4))) × Bool) :
    (doubleGraph d K j a).1=a.1 ↔ j=0 ∧ a.2=false :=
  doubleGraph_same_pair_iff d K hK j a

/-- The same complete original Q-copy physical input retains its exact amplitudes under a known full address bijection. -/
theorem original_full_copy_basis_transport {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (ψ : B → Bool → ℂ) (Q : ℕ) (ω : B → Fin (Q+1)) (x : Fin Q → A × Bool) :
    originalSuppliedCopies (fun a => ψ (e a)) Q (fun a => ω (e a)) x=
      originalSuppliedCopies ψ Q ω (fun j => (e (x j).1,(x j).2)) :=
  original_copies_address_equiv e ψ Q ω x

end QatlibTests.SCWFOriginalPhysicalConfidence
