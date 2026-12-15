/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SemiprimeFact15.MainResults.QofaOutput
public import Qatlib.Papers.SemiprimeFact15.MainResults.OrderStructure
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.OrderRecovery.ContinuedFractionOrderConsumers

@[expose] public section

/-!
# Safe-semiprime factors from one modular phase-estimation execution

[GrosshansEtAl2015], Algorithm 1, recovers the factors even when phase readout
returns a proper divisor of the order. Run the base-two modular circuit once,
decode the reduced denominator, and apply the paper's linear or quadratic
postprocessing. Off-window readouts are allowed to fail. Every accepted pair
is checked against the input modulus.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PeriodSampling.OrderRecovery
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.HspRecovery.CfOrder
open Qatlib.Papers.SemiprimeFact15.MainResults
open scoped BigOperators

namespace Qatlib.Papers.SemiprimeFact15.MainResults

/-- Make a factor pair available only when both factors are nontrivial and their product is `N`. -/
def checkedFactors (N a b : ℕ) : Option (Finset ℕ) :=
  if 1 < a ∧ 1 < b ∧ a * b = N then some {a, b} else none

/-- The source postprocessing uses a parity-adjusted denominator, a linear divisor candidate,
and the two symmetric roots of its quadratic candidate. -/
def safeFactorPostprocess (N d : ℕ) : Option (Finset ℕ) :=
  if d = 1 ∨ d = 2 then none else
    let s := sComplement d
    if 3*s < N then checkedFactors N (s+1) (N/(s+1)) else
      let m := (N+1)/2 - s
      let k := Nat.sqrt (m*m-N)
      checkedFactors N (m-k) (m+k)

/-- Execute the classical readout and verified postprocessing on the clock label. -/
def safeFactorReadout (N M : ℕ) (y : Fin M) : Option (Finset ℕ) :=
  ((cfReducedOrderDecode N M y).1.map Prod.snd).bind (safeFactorPostprocess N)

private theorem checked_factors_correct (cs : SafeSemiprime) (a b : ℕ) (ps : Finset ℕ)
    (h : checkedFactors cs.N a b = some ps) : ps = {cs.p1, cs.p2} := by
  unfold checkedFactors at h
  split at h
  · rename_i hh
    obtain ⟨ha, hb, hab⟩ := hh
    have haN : a < cs.N := by
      rw [← hab]
      nlinarith [Nat.mul_le_mul_left a (show 2 ≤ b from hb)]
    have hd : a ∣ cs.p1 * cs.p2 := ⟨b, cs.N_eq ▸ hab.symm⟩
    have haeq : a = cs.p1 ∨ a = cs.p2 := by
      rcases dvd_mul_prime_of_coprime cs.p2_prime cs.coprime_p1_p2 hd with hd | ⟨e, he, heq⟩
      · rcases (Nat.dvd_prime cs.p1_prime).mp hd with h1 | h1
        · omega
        · exact Or.inl h1
      · rcases (Nat.dvd_prime cs.p1_prime).mp he with rfl | rfl
        · exact Or.inr (by simpa only [mul_one] using heq)
        · exfalso
          rw [heq, mul_comm, ← cs.N_eq] at haN
          exact (lt_irrefl _ haN)
    have hps := (Option.some.inj h).symm
    rcases haeq with ha1 | ha2
    · have hb2 : b = cs.p2 := Nat.mul_left_cancel cs.p1_prime.pos (by rw [← ha1, hab, cs.N_eq, ha1])
      simpa only [ha1, hb2] using hps
    · have hb1 : b = cs.p1 := Nat.mul_left_cancel cs.p2_prime.pos (by
        rw [← ha2, hab, cs.N_eq, ha2, Nat.mul_comm cs.p1 cs.p2])
      rw [hps, ha2, hb1]
      exact Finset.pair_comm _ _
  · simp at h

/-- Verification guarantees the two true factors for every accepted denominator. -/
theorem safe_factor_postprocess_sound (cs : SafeSemiprime) (d : ℕ) (ps : Finset ℕ)
    (h : safeFactorPostprocess cs.N d = some ps) : ps = {cs.p1, cs.p2} := by
  unfold safeFactorPostprocess at h
  split at h
  · simp at h
  · dsimp only at h
    split at h <;> exact checked_factors_correct cs _ _ _ h

/-- Every accepted clock readout returns the two true factors, even outside the good window. -/
theorem safe_factor_readout_sound (cs : SafeSemiprime) {M : ℕ} (y : Fin M) (ps : Finset ℕ)
    (h : safeFactorReadout cs.N M y = some ps) : ps = {cs.p1, cs.p2} := by
  cases hc : (cfReducedOrderDecode cs.N M y).1 with
  | none => simp [safeFactorReadout, hc] at h
  | some decoded =>
    apply safe_factor_postprocess_sound cs decoded.2 ps
    simpa [safeFactorReadout, hc] using h

private theorem checked_factors_division (N a b : ℕ) (ha : 1<a) (hb : 1<b) (h : a*b=N) :
    checkedFactors N a (N/a) = some {a,b} := by
  have hdiv : N/a = b := by rw [← h, Nat.mul_div_cancel_left _ (by omega)]
  simp [checkedFactors, hdiv, ha, hb, h]

/-- Every useful divisor of the Carmichael exponent yields both factors. -/
theorem safe_factor_postprocess_useful (cs : SafeSemiprime) (d : ℕ)
    (hd : d ∣ 2*cs.q1*cs.q2) (h1 : d ≠ 1) (h2 : d ≠ 2) :
    safeFactorPostprocess cs.N d = some {cs.p1,cs.p2} := by
  have ha := cs.p1_prime.one_lt
  have hb := cs.p2_prime.one_lt
  unfold safeFactorPostprocess
  have hbad : ¬(d = 1 ∨ d = 2) := by simp [h1, h2]
  rw [ite_eq_right hbad]
  dsimp only
  have hl : 3 * (2 * cs.q1) < cs.N := by
    have h := Nat.mul_le_mul_left (2 * cs.q1 + 1) (show 3 ≤ 2 * cs.q2 + 1 by have := cs.q2_gt_two; omega)
    rw [cs.N_eq, cs.p1_eq, cs.p2_eq]
    omega
  have hr : 3 * (2 * cs.q2) < cs.N := by
    have h := Nat.mul_le_mul_right (2 * cs.q2 + 1) (show 3 ≤ 2 * cs.q1 + 1 by have := cs.q1_gt_two; omega)
    rw [cs.N_eq, cs.p1_eq, cs.p2_eq]
    omega
  have hlarge : ¬3 * (2 * cs.q1 * cs.q2) < cs.N := by
    have h₁ := Nat.mul_le_mul_right cs.q2 (show 3 ≤ cs.q1 from cs.q1_gt_two)
    have h₂ := Nat.mul_le_mul_left cs.q1 (show 3 ≤ cs.q2 from cs.q2_gt_two)
    rw [cs.N_eq, cs.p1_eq, cs.p2_eq]
    nlinarith [cs.q1_gt_two, cs.q2_gt_two]
  rcases sComplement_classification cs hd h1 h2 with hs | hs | hs
  · rw [hs, ite_eq_left hl, two_q1_add_one cs, checked_factors_division _ _ _ ha hb cs.N_eq.symm]
  · have hp : cs.p2 * cs.p1 = cs.N := by rw [cs.N_eq, mul_comm]
    rw [hs, ite_eq_left hr, two_q2_add_one cs, checked_factors_division _ _ _ hb ha hp, Finset.pair_comm cs.p2 cs.p1]
  · have hguard : ¬3*sComplement d < cs.N := by rw [hs]; exact hlarge
    rw [ite_eq_right hguard]
    let m := (cs.N+1)/2 - sComplement d
    let k := Nat.sqrt (m*m-cs.N)
    let u := m-k
    let v := m+k
    have hset : ({u,v} : Finset ℕ) = {cs.p1,cs.p2} := by
      simpa only [u, v, k, m, hs] using quadratic_recovery cs
    have huw : u ∈ ({cs.p1,cs.p2} : Finset ℕ) := hset ▸ Finset.mem_insert_self _ _
    have hvw : v ∈ ({cs.p1,cs.p2} : Finset ℕ) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have huv : u ≠ v := by
      intro he
      have hp (i : ℕ) (hi : i ∈ ({cs.p1,cs.p2} : Finset ℕ)) : i = v := by
        rw [← hset, he] at hi
        simpa using hi
      have hcop := cs.coprime_p1_p2
      have hpp := (hp _ (Finset.mem_insert_self _ _)).trans
        (hp _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm
      rw [hpp, Nat.coprime_self] at hcop
      omega
    change checkedFactors cs.N u v = some {cs.p1,cs.p2}
    simp only [Finset.mem_insert, Finset.mem_singleton] at huw hvw
    rcases huw with hu | hu <;> rcases hvw with hv | hv
    · exact (huv (hu.trans hv.symm)).elim
    · simp [checkedFactors, hu, hv, ha, hb, cs.N_eq]
    · rw [hu, hv, checkedFactors, ite_eq_left ⟨hb, ha, by rw [cs.N_eq, mul_comm]⟩, Finset.pair_comm cs.p2 cs.p1]
    · exact (huv (hu.trans hv.symm)).elim

/-- The chosen modular multiplier depends only on the modulus. -/
def safeBaseTwo (N : ℕ) (hN : Odd N) : (ZMod N)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hN)

private theorem safe_base_order (cs : SafeSemiprime) :
    orderOf (safeBaseTwo cs.N cs.N_odd) = cs.q1*cs.q2 ∨
      orderOf (safeBaseTwo cs.N cs.N_odd) = 2*cs.q1*cs.q2 := by
  have h := orderOf_injective (Units.coeHom (ZMod cs.N)) Units.val_injective
    (safeBaseTwo cs.N cs.N_odd)
  change orderOf ((safeBaseTwo cs.N cs.N_odd : (ZMod cs.N)ˣ) : ZMod cs.N) = _ at h
  have hval : (safeBaseTwo cs.N cs.N_odd : ZMod cs.N) = 2 := by
    rw [safeBaseTwo, ZMod.coe_unitOfCoprime, Nat.cast_two]
  rw [hval] at h
  rw [← h]
  exact orderOf_two_N cs

private theorem good_indices_count (r : ℕ) (hr : 0 < r) :
    ((Finset.univ.filter fun s : Fin r => qofaOutput r s.val ∉ badSet).card) + badTCount r = r := by
  classical
  let good := Finset.univ.filter fun s : Fin r => qofaOutput r s.val ∉ badSet
  let goodI := (Finset.Icc 1 r).filter fun s => qofaOutput r s ∉ badSet
  have h0 : qofaOutput r 0 ∈ badSet := by simp [qofaOutput, hr, badSet]
  have hlast : qofaOutput r r ∈ badSet := by simp [qofaOutput_self hr, badSet]
  have hc : good.card = goodI.card := by
    apply Finset.card_bij (fun s _ => s.val)
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      have hp : s.val ≠ 0 := fun hz => hs' (hz ▸ h0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, s.isLt.le⟩, hs'⟩
    · intro s _ t _ he
      exact Fin.ext he
    · intro s hs
      have hi := (Finset.mem_filter.mp hs).1
      have hn := (Finset.mem_filter.mp hs).2
      have ht : s < r := lt_of_le_of_ne (Finset.mem_Icc.mp hi).2 (fun he => hn (he ▸ hlast))
      exact ⟨⟨s, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  change good.card + badTCount r = r
  rw [hc, badTCount]
  simpa [goodI, Nat.card_Icc, add_comm] using
    (Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 r)
      (fun s => qofaOutput r s ∈ badSet))

private theorem safe_factor_good_window (cs : SafeSemiprime) [NeZero cs.N] (M : ℕ)
    (hN : 1 < cs.N) (hsize : 2 * cs.N^2 < M)
    (s : Fin (orderOf (safeBaseTwo cs.N cs.N_odd))) (y : Fin M)
    (hs : qofaOutput (orderOf (safeBaseTwo cs.N cs.N_odd)) s.val ∉ badSet)
    (hw : phaseDistance ((s.val:ℝ) / (orderOf (safeBaseTwo cs.N cs.N_odd):ℝ)) ((y.val:ℝ)/M)
      ≤ 1/(M:ℝ)) : safeFactorReadout cs.N M y = some {cs.p1,cs.p2} := by
  let a := safeBaseTwo cs.N cs.N_odd
  have hr := safe_base_order cs
  have hr' : 1 < orderOf a := by
    rcases hr with h | h <;> rw [h] <;> nlinarith [cs.q1_gt_two, cs.q2_gt_two]
  have hdecode : (cfReducedOrderDecode cs.N M y).1 = (reducedOrderDecode cs.N M y).1 := by
    apply cfRationalDecode_eq_bounded cs.N M _ hsize
    unfold reducedOrderNumerator
    split <;> omega
  rw [reduced_order_denominator_of_every_good_phase cs.N M a s y hN hr' hsize hw] at hdecode
  unfold safeFactorReadout
  rw [hdecode]
  simp only [Option.map_some, Option.bind_some]
  change safeFactorPostprocess cs.N (qofaOutput (orderOf a) s.val) = _
  change qofaOutput (orderOf a) s.val ∉ badSet at hs
  exact safe_factor_postprocess_useful cs _ (qofaOutput_dvd_two_q1_q2 cs _ _ (safe_base_order cs))
    (fun h => hs (by simp [h, badSet])) (fun h => hs (by simp [h, badSet]))

/-- One actual modular phase-estimation run and verified classical readout recover both factors
with probability at least `(8/π²)(1-1/(q₁q₂))`. The denominator decoder uses continued fractions.
The query and gate counts refer to the available modular-permutation circuit. -/
theorem safe_semiprime_actual_fourier_factor (cs : SafeSemiprime) [NeZero cs.N] (M : ℕ)
    (hM : 0 < M) (hsize : 2 * cs.N^2 < M) :
    let a := safeBaseTwo cs.N cs.N_odd
    (∑ y ∈ Finset.univ.filter (fun y : Fin M => safeFactorReadout cs.N M y = some {cs.p1,cs.p2}),
      (modularOrderLaw cs.N M a hM).prob y) ≥
        8 / Real.pi^2 * (1 - 1 / ((cs.q1 : ℝ)*cs.q2)) ∧
    QueryCount (modularOrderCircuit cs.N M a) = M*(M-1)/2 ∧
    GateCount (modularOrderCircuit cs.N M a) = M*(M-1)+2 := by
  classical
  dsimp only
  let a := safeBaseTwo cs.N cs.N_odd
  let r := orderOf a
  have hr : 0 < r := modular_order_pos cs.N a
  have hN : 1 < cs.N := by rw [cs.N_eq]; nlinarith [cs.p1_prime.one_lt, cs.p2_prime.one_lt]
  refine ⟨?_, (modular_order_exact_query_macro_ledger cs.N M a hM).2⟩
  let out := Finset.univ.filter (fun y : Fin M => safeFactorReadout cs.N M y = some {cs.p1,cs.p2})
  let good := Finset.univ.filter (fun s : Fin r => qofaOutput r s.val ∉ badSet)
  let mass := fun s : Fin r => ∑ y ∈ out, ‖qpeKernel M ((s.val:ℝ)/r) y‖^2
  have hw : ∀ s ∈ good, 8 / Real.pi^2 ≤ mass s := by
    intro s hs
    have hsub : Finset.univ.filter (fun y : Fin M =>
      phaseDistance ((s.val:ℝ)/r) ((y.val:ℝ)/M) ≤ 1/(M:ℝ)) ⊆ out := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, safe_factor_good_window cs M hN hsize s y
        (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hy).2⟩
    exact (offgrid_phase_window_probability M ((s.val:ℝ)/r) (by nlinarith)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  have hm : (good.card:ℝ) * (8 / Real.pi^2) ≤ ∑ s, mass s := by
    calc (good.card:ℝ) * (8 / Real.pi^2) = ∑ _s ∈ good, (8 / Real.pi^2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ good, mass s := Finset.sum_le_sum hw
      _ ≤ ∑ s, mass s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have he : (∑ y ∈ out, (modularOrderLaw cs.N M a hM).prob y) = 1/(r:ℝ) * ∑ s, mass s := by
    simp_rw [modular_order_born_uniform_orbit_spectrum cs.N M a hM _ hN]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hcount : (good.card:ℝ) + badTCount r = r := by exact_mod_cast good_indices_count r hr
  have hbad : (badTCount r : ℝ) / r = 1 / ((cs.q1:ℝ)*cs.q2) := by
    have hh := congrArg (fun x : ℚ => (x : ℝ)) (bad_probability cs r (safe_base_order cs))
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_mul] using hh
  have hfrac : (good.card:ℝ) / r = 1 - 1 / ((cs.q1:ℝ)*cs.q2) := by
    rw [← hbad, ← div_self (by positivity : (r:ℝ) ≠ 0), ← sub_div]
    congr 1
    linarith
  change _ ≤ ∑ y ∈ out, (modularOrderLaw cs.N M a hM).prob y
  rw [he, ← hfrac]
  calc 8 / Real.pi^2 * ((good.card:ℝ)/r) = 1/(r:ℝ) * ((good.card:ℝ) * (8 / Real.pi^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end Qatlib.Papers.SemiprimeFact15.MainResults
