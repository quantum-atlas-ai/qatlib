/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.Discard.ScheduledDiscard
public import Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.EqualWeightDecomposition

@[expose] public section

/-!
# Simulating a sparse Hamiltonian with equal-weight terms and fresh workspaces

The construction below Eq. (25) of [BerryEtAl2015Taylor] replaces the input
Hamiltonian by an equal-weight sum. This file charges that approximation to
the same error budget as the Taylor circuit. The comparison is with evolution
under the original input, including when a reference system is present.

The oracle for the circuit supplies the controlled one-sparse terms and their
adjoints. Each fixed matrix instruction counts once, independently of its
width. Implementing those terms from the original row and entry oracles and
decomposing the matrices into elementary gates are separate cost questions.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], arXiv:1412.4687v1, pp. 3–4.
-/

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_unitary_le_one l2_norm_one_le)
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.ResetDiscard (oaa_traceNorm_conjugation_error)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.TruncTaylor14.DiscardCore
open Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries
open Qatlib.Papers.SparseHam05.MainResults (OneSparse ColSparse)

namespace Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates

variable {N d : ℕ} {H : Operator N} {M t ε : ℝ}

private theorem transfer_error (Φ : Operator N →ₗ[ℂ] Operator N) (A B : Operator N)
    (ha : A ∈ unitaryGroup (Fin N) ℂ) (hb : B ∈ unitaryGroup (Fin N) ℂ)
    (he : 0 < ε) (hd : ‖A - B‖ ≤ ε / 4)
    (hρ : ∀ ρ : Operator N, ρ.PosSemidef → ρ.trace = 1 →
      (Φ ρ - A * ρ * Aᴴ).traceNorm ≤ ε / 2)
    (hf : finiteDiamondDistance Φ (conjBranch A) ≤ ENNReal.ofReal (ε / 2)) :
    (∀ ρ : Operator N, ρ.PosSemidef → ρ.trace = 1 → (Φ ρ - B * ρ * Bᴴ).traceNorm ≤ ε) ∧
    finiteDiamondDistance Φ (conjBranch B) ≤ ENNReal.ofReal ε := by
  have half : 2 * ‖A - B‖ ≤ ε / 2 := by linarith
  constructor
  · intro ρ hp ht
    have bound := oaa_traceNorm_conjugation_error A B ρ
      (l2_norm_unitary_le_one ha) (l2_norm_unitary_le_one hb)
    have hn : ρ.traceNorm = 1 := by
      have hr := hp.traceNorm_eq_trace
      rw [ht] at hr
      simpa using congrArg RCLike.re hr
    rw [hn, mul_one] at bound
    rw [← sub_add_sub_cancel _ (A * ρ * Aᴴ)]
    exact (Matrix.traceNorm_add_le _ _).trans
      ((add_le_add (hρ ρ hp ht) (bound.trans half)).trans_eq (add_halves ε))
  have bias : finiteDiamondDistance (conjBranch A) (conjBranch B) ≤ ENNReal.ofReal (ε / 2) := by
    apply finiteDiamondDistance_le_of_uniform _ _ ε he.le
    intro r X
    rw [tensorLeft_conjBranch, tensorLeft_conjBranch]
    have hi := (unitaryGroup (Fin r) ℂ).one_mem
    have bound := oaa_traceNorm_conjugation_error _ _ X
      (l2_norm_unitary_le_one (tensorGate_unitary ha hi))
      (l2_norm_unitary_le_one (tensorGate_unitary hb hi))
    rw [tensorGate_sub_left, l2_norm_tensorGate] at bound
    refine bound.trans (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg X))
    have h₁ : ‖(1 : Operator r)‖ ≤ 1 := l2_norm_one_le
    linarith [mul_le_of_le_one_right (norm_nonneg (A - B)) h₁]
  have ht := (finiteDiamondNorm_algebra N N N (Φ - conjBranch A)
    (conjBranch A - conjBranch B) 0).1
  rw [sub_add_sub_cancel] at ht
  unfold finiteDiamondDistance at *
  refine (mul_le_mul_right ht (1/2 : ℝ≥0∞)).trans ?_
  rw [mul_add]
  refine (add_le_add hf bias).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The same one-sparse terms give an executed schedule, exact operation counts and
an accuracy guarantee for the original Hamiltonian. The Hamiltonian approximation
uses tolerance ε/(4t), leaving ε/2 in trace norm for the entire sequence of Taylor
segments. The finite diamond distance is half the stabilized trace-norm distance. -/
theorem sparse_discard_simulation (hH : H.IsHermitian) (hd : 0 < d)
    (hs : ColSparse d H) (hb : ∀ i j, ‖H i j‖ ≤ M)
    (ht : 0 < t) (he : 0 < ε) (hx : 1 ≤ (d : ℝ) ^ 2 * M * t / ε) :
    let γ := ε / (4 * t)
    let τ := (d : ℝ) ^ 2 * M * t
    ∃ (L : ℕ) (V : Fin L → Operator N) (j₀ : Fin L),
      let h := fun _ : Fin L => γ
      let G := ∑ j, (γ : ℂ) • V j
      let T := t * (L * γ)
      let r := ⌈T / Real.log 2⌉₊
      let ts := segmentTimes (L * γ) t
      let K := discardOrder r (ε / 2)
      let words := ts.map (fun u => sourceTaylorDiscardWord (I := Fin N) h j₀ u K)
      let Φ := scheduledChannel h V j₀ K ts
      let W := HamiltonianEvolution H t
      (∀ j, OneSparse (V j) ∧ (V j).IsHermitian ∧ V j * V j = 1 ∧ V j ∈ unitaryGroup (Fin N) ℂ) ∧
      G.IsHermitian ∧ ‖G - H‖ ≤ γ ∧ (L : ℝ) = 4 * T / ε ∧ T ≤ 8 * τ ∧
      ts.length = r ∧ ts.sum = t ∧
      (∀ w ∈ words, WellFormedAdjointCircuit w) ∧
      (words.map adjointQueryCount).sum = 3 * r * K ∧
      (words.map adjointGateCount).sum = r * (6 * K + 12) ∧
      CompletelyPositive Φ ∧ TracePreserving Φ ∧
      (∀ ρ : Operator N, ρ.PosSemidef → ρ.trace = 1 → (Φ ρ - W * ρ * Wᴴ).traceNorm ≤ ε) ∧
      finiteDiamondDistance Φ (conjBranch W) ≤ ENNReal.ofReal ε := by
  intro γ τ
  obtain ⟨L, V, hL, hV, hG, herr, hev, _, heq, hT, hc, _⟩ :=
    sparse_equal_weight_decomposition hH hd hs hb ht he hx
  let j₀ : Fin L := ⟨0, hL⟩
  let h := fun _ : Fin L => γ
  have hg : 0 < γ := by unfold γ; positivity
  have hm : taylorLambda h = L * γ := by simp [taylorLambda, h, abs_of_pos hg]
  have hp : 0 < taylorLambda h := by rw [hm]; positivity
  have sim := scheduled_discard h V j₀ (fun j => (hV j).2.2.2) hG hp ht.le (half_pos he)
  rw [hm] at sim
  dsimp only at sim
  rw [mul_comm ((L : ℝ) * γ) t] at sim
  obtain ⟨hlen, hsum, _, hw, hq, hgate, hcp, htr, hstate, hdiamond⟩ := sim
  rw [heq] at hc hT
  have htau : t * (L * γ) ≤ 8 * τ := hT.trans_eq (by unfold τ; ring)
  refine ⟨L, V, j₀, hV, hG, herr, hc, htau, hlen, hsum, hw, hq, hgate, hcp, htr, ?_⟩
  exact transfer_error _ _ _ (hamiltonianEvolution_unitary hG _)
    (hamiltonianEvolution_unitary hH _) he hev hstate hdiamond

-- Smaller segment counts use a weakly smaller precision threshold. The
-- bounded factorial search is exact even when it returns degree zero.
private theorem order_mono {r s : ℕ} (hrs : r ≤ s) (he : 0 < ε) :
    discardOrder r ε ≤ discardOrder s ε := by
  have mono : Monotone factorialTaylorCutoff := by
    intro i j hij
    have h := factorial_taylor_native_cutoff_and_rate.1
    by_contra! hlt
    exact ((h i).2.1 _ hlt).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) hij).trans (h j).1)
  apply mono
  apply Nat.clog_mono_right
  apply Nat.ceil_mono
  gcongr

/-- For scaled sparse time τ ≥ 1 and large enough x = τ/ε, the sum of the two
operation counts in `sparse_discard_simulation` is at most C τ log x / log log x.
Only the upper bound on the constructed time T is needed. In particular, a
decomposition with T below one or a single short segment is covered. -/
theorem sparse_discard_cost_rate :
    ∃ C x₀ : ℝ, 0 < C ∧ 512 ≤ x₀ ∧
    ∀ τ ε T : ℝ, 1 ≤ τ → 0 < ε → T ≤ 8 * τ →
      let x := τ / ε
      let r := ⌈T / Real.log 2⌉₊
      let K := discardOrder r (ε / 2)
      x₀ ≤ x → ((3 * r * K + r * (6 * K + 12) : ℕ) : ℝ) ≤
        C * τ * Real.log x / Real.log (Real.log x) := by
  obtain ⟨C, x₀, hC, _, rate⟩ := segment_cutoff_rate
  refine ⟨24 * (18 * C + 12), max 512 x₀, by positivity, le_max_left _ _, ?_⟩
  intro τ ε T hτ he ht x r K hx
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
  have hp : 0 < x := by linarith
  have hτ₀ : 0 < τ := by linarith
  have hwide : x ≤ 512 * x := by linarith
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hp]
    linarith [Real.exp_one_lt_d9]
  have hlog₀ : 0 < Real.log x := by linarith
  have hd : 0 < Real.log (Real.log x) := Real.log_pos hlog
  have hlo : Real.log (Real.log x) ≤ Real.log (Real.log (512 * x)) :=
    Real.log_le_log hlog₀ (Real.log_le_log hp hwide)
  have hhi : Real.log (512 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num) hx₁]
  let s := ⌈8 * τ / Real.log 2⌉₊
  have hrs : r ≤ s :=
    Nat.ceil_mono (div_le_div_of_nonneg_right ht (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have est := rate (8 * τ) (ε / 64) (by linarith) (by positivity)
  dsimp only at est
  rw [show 8 * τ / (ε / 64) = 512 * x by unfold x; ring] at est
  obtain ⟨_, hs, hpos, hk⟩ := est (hx₂.trans hwide)
  have hr : (r : ℝ) ≤ 24 * τ :=
    (Nat.cast_le.mpr hrs).trans (hs.trans_eq (by ring))
  have hk' : (K : ℝ) * Real.log (Real.log x) ≤ C * (2 * Real.log x) := by
    have hm := order_mono hrs (half_pos he)
    unfold K
    unfold discardOrder at hm ⊢
    rw [show ε / 2 / 32 = ε / 64 by ring] at hm ⊢
    exact (mul_le_mul (Nat.cast_le.mpr hm) hlo hd.le (Nat.cast_nonneg _)).trans
      (((le_div_iff₀ hpos).mp hk).trans (mul_le_mul_of_nonneg_left hhi hC.le))
  have hstep : (9 * (K : ℝ) + 12) * Real.log (Real.log x) ≤ (18 * C + 12) * Real.log x := by
    linarith [Real.log_le_sub_one_of_pos hlog₀]
  apply (le_div_iff₀ hd).mpr
  push_cast
  calc
    _ = (r : ℝ) * ((9 * (K : ℝ) + 12) * Real.log (Real.log x)) := by ring
    _ ≤ 24 * τ * ((18 * C + 12) * Real.log x) :=
      mul_le_mul hr hstep (by positivity) (by positivity)
    _ = _ := by ring

end Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates
