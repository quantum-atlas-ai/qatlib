/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.EndpointPenalties
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryReduction
public import Qatlib.Papers.AdiabEquiv04.MainResults.PropagationEnergy

@[expose] public section

/-!
# Unique ground states of the physical clock endpoints

In [AharonovEtAl2007Adiabatic], §3.1.1, the clock and input penalties
force every zero-energy vector to be supported on legal clock strings
and to have only the all-zero computational input at time zero.
The positive propagation terms determine every successive clock slice
by the corresponding circuit gate. This gives precisely the normalized
history state as the unique final ground state up to phase.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A vector supported on legal clocks is the sum of its clock-tagged
computational slices. -/
private theorem legal_slice_reconstruct {n L : ℕ} (v : Vector (TotalBasis n L))
    (h : ∀ x : TotalBasis n L, v x ≠ 0 → ∃ t : Fin (L + 1), x.2 = legalClock L t) :
    v = ∑ t : Fin (L + 1), clockTagged (legalClock L t) (clockSlice v (legalClock L t)) := by
  classical
  funext x
  rw [Finset.sum_apply]
  by_cases hx : ∃ t : Fin (L + 1), x.2 = legalClock L t
  · obtain ⟨t, ht⟩ := hx
    rw [Finset.sum_eq_single t]
    · simp only [clockTagged, ht, ite_true, clockSlice]
      exact congrArg v (Prod.ext rfl ht)
    · intro j _ hj
      have hjx : x.2 ≠ legalClock L j := fun he => hj (legal_clock_injective L (he.symm.trans ht))
      simp [clockTagged, hjx]
    · simp
  · have hz : v x = 0 := by
      by_contra hz
      exact hx (h x hz)
    rw [hz]
    symm
    refine Finset.sum_eq_zero (fun t _ => ?_)
    have ht : x.2 ≠ legalClock L t := fun he => hx ⟨t, he⟩
    simp [clockTagged, ht]

/-- A zero propagation block on a clock-supported vector enforces the
circuit recurrence on the two computational slices. -/
private theorem source_prop_slice_recurrence {n L : ℕ} (hL : 2 ≤ L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (l : Fin L) (v : Vector (TotalBasis n L))
    (h : ∀ x : TotalBasis n L, v x ≠ 0 → ∃ t : Fin (L + 1), x.2 = legalClock L t)
    (hzero : (sourceProp hL U l).mat *ᵥ v = 0) :
    clockSlice v (legalClock L l.succ) = U *ᵥ clockSlice v (legalClock L l.castSucc) := by
  classical
  funext p
  let y : TotalBasis n L := (p, legalClock L l.succ)
  let vAfter := clockSlice v (legalClock L l.succ)
  let vBefore := clockSlice v (legalClock L l.castSucc)
  let A := (sourceProp hL U l).mat
  have hne : l.castSucc ≠ l.succ := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  have hClockNe : legalClock L (l.val + 1) ≠ legalClock L l.val := by
    intro he
    have hh : (fun t : Fin (L + 1) => legalClock L t) l.succ =
        (fun t : Fin (L + 1) => legalClock L t) l.castSucc := he
    exact hne (legal_clock_injective L hh).symm
  have hpeak (t : Fin (L + 1)) :
      (A *ᵥ clockTagged (legalClock L t) (clockSlice v (legalClock L t))) y =
        (if t = l.succ then vAfter p else 0) -
          (if t = l.castSucc then (U *ᵥ vBefore) p else 0) := by
    dsimp only [A]
    rw [source_prop_on_legal_clock]
    by_cases hprev : t = l.castSucc
    · subst t
      simp [hne, y, clockTagged, hClockNe, vBefore]
    · by_cases hnext : t = l.succ
      · subst t
        simp [hne.symm, y, clockTagged, hClockNe, vAfter]
      · simp [hprev, hnext]
  have hsum := congrArg (fun v => (A *ᵥ v) y) (legal_slice_reconstruct v h)
  change (A *ᵥ v) y =
    (A *ᵥ (∑ t : Fin (L + 1), clockTagged (legalClock L t) (clockSlice v (legalClock L t)))) y
    at hsum
  rw [Matrix.mulVec_sum, Finset.sum_apply] at hsum
  simp_rw [hpeak] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  simp at hsum
  have hz : (A *ᵥ v) y = 0 := congrFun hzero y
  rw [hz] at hsum
  exact sub_eq_zero.mp hsum.symm

/-- The final source Hamiltonian is nonnegative on every physical vector. -/
theorem source_final_nonnegative {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    IsPositive (sourceFinal n L hL gates).mat := by
  let A := fun l : Fin L => (sourceProp hL (gateMatrix (gates l)) l).mat
  have hA (l : Fin L) : IsPositive (A l) := by
    intro v
    dsimp only [A]
    rw [source_prop_rayleigh_eq_normSq hL _ (gate_matrix_unitary (gates l))]
    exact Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)
  have hsum : IsPositive (∑ l, A l) := IsPositive.finset_sum _ (fun l _ => hA l)
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hpos := ((hsum.real_smul hhalf).add (input_penalty_nonnegative n L hL)).add
    (clock_penalty_nonnegative n L hL)
  simpa only [sourceFinal, A, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    using hpos

/-- The history vector is annihilated by the actual final Hamiltonian.
On the history span the final clock is a Gram matrix of clock
differences, so its constant vector has zero energy. -/
theorem source_final_history_zero {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    (sourceFinal n L hL gates).mat *ᵥ historyState gates = 0 := by
  let C : Vector (Fin (L + 1)) := fun _ => ((↑(Real.sqrt ((L : ℝ) + 1)) : ℂ)⁻¹)
  let E := historyEmbedding (L := L) gates
  have hEmbed : E *ᵥ C = historyState gates := by
    funext x
    simp only [E, C, historyEmbedding, historyState, Matrix.mulVec, dotProduct, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm (gamma (L := L) gates t x) ((↑(Real.sqrt ((L : ℝ) + 1)) : ℂ)⁻¹)
  have hD : clockDiff L *ᵥ C = 0 := by
    funext t
    simp [Matrix.mulVec, dotProduct, clockDiff, sub_mul, Finset.sum_sub_distrib, ite_mul, C]
  have hC : S0Final L *ᵥ C = 0 := by
    rw [final_eq_gram L (by omega), smul_mulVec, ← mulVec_mulVec, hD, mulVec_zero, smul_zero]
  rw [← hEmbed, mulVec_mulVec, final_history_intertwines hL gates,
    ← mulVec_mulVec, hC, mulVec_zero]

/-- Any zero-energy vector of the actual final Hamiltonian is a
complex scalar multiple of the normalized history vector. -/
theorem source_final_zero_energy_history {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (v : Vector (TotalBasis n L)) (h : rayleigh (sourceFinal n L hL gates).mat v = 0) :
    ∃ z : ℂ, v = z • historyState gates := by
  let A := fun l : Fin L => (sourceProp hL (gateMatrix (gates l)) l).mat
  have hA (l : Fin L) : 0 ≤ rayleigh (A l) v := by
    dsimp only [A]
    rw [source_prop_rayleigh_eq_normSq hL _ (gate_matrix_unitary (gates l))]
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  change rayleigh ((1 / 2 : ℂ) • (∑ l, A l) + Hinput n L hL + Hclock n L hL) v = 0 at h
  rw [rayleigh_add, rayleigh_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    rayleigh_real_smul, rayleigh_finset_sum] at h
  have hAn : 0 ≤ ∑ l : Fin L, rayleigh (A l) v := Finset.sum_nonneg (fun l _ => hA l)
  have hi := input_penalty_nonnegative n L hL v
  have hc := clock_penalty_nonnegative n L hL v
  have hClock : rayleigh (Hclock n L hL) v = 0 := by linarith
  have hInput : rayleigh (Hinput n L hL) v = 0 := by linarith
  have hsum : (∑ l : Fin L, rayleigh (A l) v) = 0 := by linarith
  have hSupport (x : TotalBasis n L) (hx : v x ≠ 0) :
      ∃ t : Fin (L + 1), x.2 = legalClock L t :=
    legal_support_of_clock_penalty_zero hL v hClock x hx
  have hstep (l : Fin L) :
      clockSlice v (legalClock L l.succ) =
        gateMatrix (gates l) *ᵥ clockSlice v (legalClock L l.castSucc) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hA l)).1 hsum l (Finset.mem_univ l)
    dsimp only [A] at hz
    have hu := gate_matrix_unitary (gates l)
    rw [source_prop_rayleigh_eq_normSq hL _ hu] at hz
    have hd := vector_zero_of_normSq_zero _ hz
    apply source_prop_slice_recurrence hL _ l v hSupport
    rw [source_prop_eq_gram hL _ hu, ← mulVec_mulVec, hd, mulVec_zero]
  let z := v ((fun _ => 0), legalClock L 0)
  have h0 : clockSlice v (legalClock L 0) = z • alpha gates 0 := by
    rw [alpha_zero]
    funext x
    by_cases hx : x = (fun _ => 0)
    · subst x
      simp [z, zeroBasis, clockSlice]
    · have hv : v (x, legalClock L 0) = 0 := by
        by_contra hv
        have hc : (legalClock L 0) ⟨0, by omega⟩ = 0 := by simp [legalClock]
        exact hx (zero_input_of_input_penalty_zero hL v hInput (x, legalClock L 0) hc hv)
      simp [clockSlice, zeroBasis, hx, hv]
  have hSlice (t : ℕ) (ht : t ≤ L) : clockSlice v (legalClock L t) = z • alpha gates t := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      let l : Fin L := ⟨t, by omega⟩
      change clockSlice v (legalClock L l.succ) = z • alpha gates (t + 1)
      rw [hstep l]
      change gateMatrix (gates t) *ᵥ clockSlice v (legalClock L t) = _
      rw [ih (by omega), Matrix.mulVec_smul]
      unfold alpha
      rw [prefix_succ, ← mulVec_mulVec]
  have hv : v = z • (∑ t : Fin (L + 1), gamma (L := L) gates t) := by
    calc
      _ = ∑ t : Fin (L + 1), clockTagged (legalClock L t) (clockSlice v (legalClock L t)) :=
        legal_slice_reconstruct v hSupport
      _ = _ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hSlice t (by omega)]
        funext x
        by_cases hx : x.2 = legalClock L t
        · simp [clockTagged, gamma, hx]
        · simp [clockTagged, gamma, hx]
  let r := (↑(Real.sqrt ((L : ℝ) + 1)) : ℂ)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < ((L : ℝ) + 1))).ne'
  refine ⟨z * r, ?_⟩
  change v = (z * r) • (r⁻¹ • (∑ t : Fin (L + 1), gamma (L := L) gates t))
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hr, mul_one]

/-- Claim 3.3 of [AharonovEtAl2007Adiabatic]. The normalized history
vector witnesses the unique ground state of the actual final endpoint. -/
theorem source_final_unique_ground {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    IsGroundVector (sourceFinal n L hL gates) (historyState gates) ∧
      ∀ v, IsGroundVector (sourceFinal n L hL gates) v →
        ∃ z : ℂ, Complex.normSq z = 1 ∧ v = z • historyState gates := by
  have hNorm : IsNormalized (historyState (L := L) gates) := history_state_normalized gates
  have hZero : rayleigh (sourceFinal n L hL gates).mat (historyState gates) = 0 := by
    rw [rayleigh, source_final_history_zero hL gates, dotProduct_zero, Complex.zero_re]
  refine ⟨⟨hNorm, fun w _ => ?_⟩, ?_⟩
  · rw [hZero]
    exact source_final_nonnegative hL gates w
  · intro v hv
    have hb := hv.2 (historyState gates) hNorm
    rw [hZero] at hb
    obtain ⟨z, hz⟩ := source_final_zero_energy_history hL gates v
      (le_antisymm hb (source_final_nonnegative hL gates v))
    exact ⟨z, normSq_phase_of_normalized _ _ z hNorm hv.1 hz, hz⟩

/-- Both endpoints of the physical interpolation have a unique
ground state, as required by Definition 2.2. -/
theorem source_path_unique_ground_endpoints {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    HasUniqueGroundState (sourcePath n L hL gates 0) ∧
      HasUniqueGroundState (sourcePath n L hL gates 1) := by
  have h0 : sourcePath n L hL gates 0 = Hinit n L hL := by
    unfold sourcePath Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp
  have h1 : sourcePath n L hL gates 1 = sourceFinal n L hL gates := by
    unfold sourcePath Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp
  rw [h0, h1]
  exact ⟨initial_unique_ground hL gates, historyState gates, source_final_unique_ground hL gates⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
