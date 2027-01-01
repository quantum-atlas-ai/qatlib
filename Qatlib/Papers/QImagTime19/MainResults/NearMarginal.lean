/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MarginalTarget
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The retained neighborhood in the printed Equation (29)

On one site the whole register is the neighborhood of a one-site term
for every nonnegative radius. A normalized imaginary-time step changes
its marginal even though the correlation condition is satisfied. This
refutes the retained-neighborhood estimate as printed on page 8 of
[QImagTime19]. It does not refute an estimate on the complement or the
existence of a local unitary in Theorem 1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.NearMarginal

open Matrix Filter LatticeSupport MarginalTarget
open scoped Matrix.Norms.L2Operator Topology

/-- The zero-separation estimate for any unit vector and arbitrary observables. -/
theorem zero_separation {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : State I} (hψ : ‖ψ‖ = 1) (C : ℝ) :
    CorrelationLengthBound (fun _ _ => 0) C ψ := by
  intro A B
  let c := inner ℂ ψ (act B ψ)
  let η := act B ψ - c • ψ
  have hperp : inner ℂ ψ η = 0 := by
    rw [show η = _ from rfl, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hψ]
    simp [c]
  have h₀ : inner ℂ (c • ψ) η = 0 := by rw [inner_smul_left, hperp, mul_zero]
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₀
  rw [show c • ψ + η = act B ψ by exact add_sub_cancel _ _] at hn
  have hη : ‖η‖ ≤ ‖act B ψ‖ := by nlinarith [sq_nonneg ‖c • ψ‖, norm_nonneg (act B ψ)]
  have bound (M : Matrix I I ℂ) (φ : State I) : ‖act M φ‖ ≤ ‖M‖ * ‖φ‖ :=
    Matrix.l2_opNorm_mulVec M φ
  have hid : connectedCorrelation ψ A B = inner ℂ ψ (act A η) := by
    simp only [connectedCorrelation, act_mul, η, act_sub, act_smul, inner_sub_right,
      inner_smul_right, c, mul_comm]
  rw [hid, neg_zero, zero_div, Real.exp_zero, mul_one]
  calc
    _ ≤ ‖ψ‖ * ‖act A η‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖η‖ := by rw [hψ, one_mul]; exact bound A η
    _ ≤ ‖A‖ * ‖B‖ := by
      exact mul_le_mul_of_nonneg_left (hη.trans (by simpa [hψ] using bound B ψ))
        (norm_nonneg _)

/-- A single physical site. -/
abbrev Register := Fin 1 → Bool

/-- The site is at the origin of the integer line. -/
def placement : Fin 1 ↪ (Fin 1 → ℤ) where
  toFun _ _ := 0
  inj' := fun _ _ _ => Subsingleton.elim _ _

/-- The one-qubit plus state. -/
def input : State Register :=
  (EuclideanSpace.equiv Register ℂ).symm (fun _ => (Real.sqrt (1/2) : ℝ))

/-- The Hamiltonian is Pauli Z on the only site. -/
def term : Matrix Register Register ℂ :=
  Matrix.diagonal fun x => if x 0 then -1 else 1

/-- The actual renormalized Trotter trajectory with m = n = 1 and β = 1/2. -/
def trajectory : ℕ → State Register :=
  trotterSeq (m := 1) (fun _ => term) (1/2) input

/-- The single factor is the one-qubit plus state. -/
theorem input_product (x : Register) :
    amp input x = ∏ i : Fin 1, (fun _ : Bool => (Real.sqrt (1/2) : ℂ)) (x i) := by
  simp [input,amp]

/-- A nonnegative radius retains the entire site. -/
theorem full_ball {v : ℝ} (hv : 0 ≤ v) :
    neighborhood placement {0} v = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  exact subset_neighborhood placement {0} hv (Finset.mem_singleton.mpr (Subsingleton.elim i 0))

/-- The initial state is normalized. -/
theorem input_norm : ‖input‖ = 1 := by
  have hs : ‖input‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [input, Register, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [norm_nonneg input]

/-- The one-local generator is Hermitian and has operator norm one. -/
theorem term_spec : term.IsHermitian ∧ ‖term‖ = 1 := by
  have hh : term.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst j
      cases hx : i 0 <;> simp [term, hx]
    · simp [term, h, Ne.symm h]
  have hu : term ∈ Matrix.unitaryGroup Register ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hh.eq]
    ext i j
    simp [term, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  exact ⟨hh, CStarRing.norm_of_mem_unitary hu⟩

/-- Every state in the trajectory is normalized and obeys Eq. (24) on
the one-site lattice, where all nonempty supports have distance zero. -/
theorem trajectory_spec (s : ℕ) :
    ‖trajectory s‖ = 1 ∧ CorrelationLengthBound (fun _ _ => 0) 1 (trajectory s) := by
  have h : ‖trajectory s‖ = 1 :=
    trotterSeq_norm_eq_one (m := 1) (fun _ => term) _ input_norm s
  exact ⟨h,zero_separation h 1⟩

private def raw : State Register := act (NormedSpace.exp ((-(1/2 : ℝ)) • term)) input

private theorem component (x : Register) :
    amp raw x = (Real.exp (if x 0 then 1/2 else -(1/2)) : ℂ) * amp input x := by
  rw [raw, term, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  simp only [amp, act, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_diagonal,
    Pi.smul_apply, Complex.real_smul, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  split <;> norm_num

/-- The actual one-step marginal differs from its initial value. -/
theorem changed :
    marginal Finset.univ (trajectory 1) ≠ marginal Finset.univ (trajectory 0) := by
  intro he
  have hx (x : Register) :
      ‖(‖raw‖ : ℂ)⁻¹‖ * Real.exp (if x 0 then 1/2 else -(1/2)) = 1 := by
    have hd := congrArg (fun M => M (fun i => x i) (fun i => x i)) he
    rw [marginal_full, marginal_full] at hd
    have hd' := congrArg norm hd
    change ‖amp (normalize raw) x * star (amp (normalize raw) x)‖ =
      ‖amp input x * star (amp input x)‖ at hd'
    simp only [norm_mul, norm_star] at hd'
    have heq : ‖amp (normalize raw) x‖ = ‖amp input x‖ := by
      nlinarith [norm_nonneg (amp (normalize raw) x), norm_nonneg (amp input x)]
    have hn : ‖amp input x‖ ≠ 0 := by
      simp [input, amp]
    have hdef : amp (normalize raw) x = (‖raw‖ : ℂ)⁻¹ * amp raw x := rfl
    rw [hdef, component, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at heq
    exact mul_right_cancel₀ hn (heq.trans (one_mul _).symm)
  have ha := hx (fun _ => false)
  have hb := hx (fun _ => true)
  simp only [Bool.false_eq_true, ↓reduceIte] at ha hb
  have hn : ‖(‖raw‖ : ℂ)⁻¹‖ ≠ 0 := fun h => by rw [h, zero_mul] at ha; norm_num at ha
  exact (Real.exp_lt_exp.mpr (by norm_num : -(1/2 : ℝ) < 1/2)).ne
    (mul_left_cancel₀ hn (ha.trans hb.symm))

/-- For all sufficiently large radii the final bound in Eq. (29) fails
when the neighborhood itself is retained, even at n = 2β. -/
theorem equation29_counterexample :
    term.IsHermitian ∧ ‖term‖ ≤ 1 ∧ ‖input‖ = 1 ∧
    (∀ s, CorrelationLengthBound (fun _ _ => 0) 1 (trajectory s)) ∧
    ∀ᶠ v : ℝ in atTop, 2 * Real.exp (-v / 1) <
      traceDist (marginal (neighborhood placement {0} v) (trajectory 1))
        (marginal (neighborhood placement {0} v) (trajectory 0)) := by
  refine ⟨term_spec.1,term_spec.2.le,input_norm,fun s => (trajectory_spec s).2,?_⟩
  have ht : Tendsto (fun v : ℝ => 2 * Real.exp (-v)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually (gt_mem_nhds
    (traceDist_pos changed))] with v hv h
  rw [full_ball hv, div_one]
  exact h

end Qatlib.Papers.QImagTime19.MainResults.NearMarginal
