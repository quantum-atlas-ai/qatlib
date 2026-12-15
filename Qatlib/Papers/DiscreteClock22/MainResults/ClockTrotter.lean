/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockAccumulation
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RelabelOperatorNorm
public import Qatlib.Papers.ManyBodySim96.MainResults.LocalEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trotter error for the coupled discrete-clock Hamiltonian

In [DiscreteClock22], Eq. (74) separates the clock transport and the
sector Hamiltonian. The sign of the transport generator below agrees
with the positive-time clock shift of Eqs. (51)–(52). The Lie error is
controlled by the same cyclic step quotient as the source commutator.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ManyBodySim96.MainResults (exp_reindex exp_tensor_right_one)
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

private theorem lie_bound {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    ‖HamiltonianEvolution B t * HamiltonianEvolution A t - HamiltonianEvolution (A + B) t‖ ≤
      t ^ 2 / 2 * ‖pfComm B A‖ := by
  let e := Fintype.equivFin I
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hherm (X : Matrix I I ℂ) (hX : X.IsHermitian) : (f X).IsHermitian := by
    change (Matrix.reindex e e X)ᴴ = Matrix.reindex e e X
    rw [Matrix.conjTranspose_reindex, hX.eq]
  have he (X : Matrix I I ℂ) : HamiltonianEvolution (f X) t = f (HamiltonianEvolution X t) := by
    unfold HamiltonianEvolution
    rw [← map_smul f]
    exact exp_reindex e _
  have h := product_formula_lie_two_term (Fintype.card I) (f A) (f B) t (hherm A hA) (hherm B hB)
  unfold pfLie at h
  unfold pfComm at h ⊢
  rw [← map_add f, he, he, he, ← map_mul f, ← map_sub f,
    ← map_mul f, ← map_mul f, ← map_sub f] at h
  simpa only [show ∀ X : Matrix I I ℂ, ‖f X‖ = ‖X‖ from l2_norm_relabelGate e] using h

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The clock-only part of the generator, oriented toward increasing
clock centers for positive system evolution time. -/
noncomputable def clockGenerator (δ : ℝ) : Matrix (ι × ZMod N) (ι × ZMod N) ℂ :=
  -TensorGate (1 : Matrix ι ι ℂ) (clockGen δ)

/-- The joint Hamiltonian whose first-order splitting is the actual
clock-controlled evolution followed by the signed clock transport. -/
noncomputable def clockHamiltonian (H : ZMod N → Matrix ι ι ℂ) (δ : ℝ) :
    Matrix (ι × ZMod N) (ι × ZMod N) ℂ := Matrix.blockDiagonal H + clockGenerator δ

omit [NeZero N] [Fintype ι] [DecidableEq ι] in
private theorem block_herm (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) :
    (Matrix.blockDiagonal H).IsHermitian := by
  change (Matrix.blockDiagonal H)ᴴ = Matrix.blockDiagonal H
  rw [Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun j => (hH j).eq)

omit [Fintype ι] in
private theorem gen_herm (δ : ℝ) : (clockGenerator (ι := ι) (N := N) δ).IsHermitian := by
  change (clockGenerator (ι := ι) (N := N) δ)ᴴ = _
  simp only [clockGenerator, Matrix.conjTranspose_neg, tensorGate_conjTranspose,
    Matrix.conjTranspose_one, (clock_gen_herm δ).eq]

private theorem gen_exp (δ τ : ℝ) :
    HamiltonianEvolution (clockGenerator (ι := ι) (N := N) δ) τ =
      TensorGate (1 : Matrix ι ι ℂ) (clockFree δ τ) := by
  let e := Equiv.prodComm (ZMod N) ι
  let c : ℂ := -Complex.I * ((-τ : ℝ) : ℂ)
  have hcast : -(-Complex.I * (τ : ℂ)) = c := by dsimp [c]; push_cast; ring
  rw [clock_free_exp]
  unfold HamiltonianEvolution clockGenerator
  rw [smul_neg, ← neg_smul, hcast]
  change NormedSpace.exp (c • TensorGate (1 : Matrix ι ι ℂ) (clockGen δ)) =
    TensorGate (1 : Matrix ι ι ℂ) (NormedSpace.exp (c • clockGen δ))
  have hswap (X : Matrix (ZMod N) (ZMod N) ℂ) :
      Matrix.reindex e e (X ⊗ₖ (1 : Matrix ι ι ℂ)) = TensorGate (1 : Matrix ι ι ℂ) X :=
    relabelGate_prodComm X 1
  have harg : c • TensorGate (1 : Matrix ι ι ℂ) (clockGen δ) =
      Matrix.reindex e e ((c • clockGen δ) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [hswap]
    exact (Matrix.kronecker_smul c (1 : Matrix ι ι ℂ) (clockGen (N := N) δ)).symm
  rw [harg, exp_reindex, exp_tensor_right_one, hswap]

omit [DecidableEq ι] in
private theorem joint_mul (H : ZMod N → Matrix ι ι ℂ) (u : QState (ι × ZMod N)) :
    (fun j i => (Matrix.blockDiagonal H *ᵥ u) (i, j)) =
      clockControl H (fun j i => u (i, j)) := by
  funext j i
  simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, clockControl]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_eq_single j]
  · simp
  · intro s hs
    simp [Ne.symm hs]

private theorem free_mul (δ : ℝ) (hδ : δ ≠ 0) (u : QState (ι × ZMod N)) :
    (fun j i => (TensorGate (1 : Matrix ι ι ℂ) (clockGen δ) *ᵥ u) (i, j)) =
      clockDiff δ (fun j i => u (i, j)) := by
  funext j i
  have h : (TensorGate (1 : Matrix ι ι ℂ) (clockGen δ) *ᵥ u) (i, j) =
      (clockGen δ *ᵥ fun s => u (i, s)) j := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro a ha
      simp [Ne.symm ha]
  rw [h]
  exact congrFun (clock_gen_run hδ (fun j i => u (i, j)) i) j

/-- The matrix commutator of the physical transport and sector generators
is controlled by the maximum cyclic step quotient, independently of the
system and clock dimensions. -/
theorem clock_comm_norm (H : ZMod N → Matrix ι ι ℂ) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) :
    ‖pfComm (clockGenerator δ) (Matrix.blockDiagonal H)‖ ≤ C := by
  let Q := TensorGate (1 : Matrix ι ι ℂ) (clockGen (N := N) δ)
  let A := Matrix.blockDiagonal H
  change ‖(-Q) * A - A * (-Q)‖ ≤ C
  have hsign : (-Q) * A - A * (-Q) = -(Q * A - A * Q) := by
    rw [Matrix.neg_mul, Matrix.mul_neg]
    abel
  rw [hsign, norm_neg]
  apply l2_opNorm_le_of_mulVec_le hC
  intro u
  have hn (v : QState (ι × ZMod N)) :
      ‖toEuclidean_fromVec v‖ = ‖clockState (fun j i => v (i, j))‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (clock_joint_sq v)
  rw [hn, hn]
  have he :
      (fun j i => ((Q * A - A * Q) *ᵥ u) (i, j)) =
        (fun j i => clockDiff δ (clockControl H (fun j i => u (i, j))) j i -
          clockControl H (clockDiff δ (fun j i => u (i, j))) j i) := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hleft := (free_mul δ hδ.ne' (A *ᵥ u)).trans
      (congrArg (clockDiff δ) (joint_mul H u))
    have hright := (joint_mul H (Q *ᵥ u)).trans
      (congrArg (clockControl H) (free_mul δ hδ.ne' u))
    funext j i
    change (Q *ᵥ (A *ᵥ u)) (i, j) - (A *ᵥ (Q *ᵥ u)) (i, j) = _
    exact congrArg₂ Sub.sub (congrFun (congrFun hleft j) i) (congrFun (congrFun hright j) i)
  rw [he]
  exact clock_norm H (fun j i => u (i, j)) hδ hC hstep

/-- The one-step coupled evolution differs from the implemented Lie word
by the quadratic split-step bound. -/
theorem clock_lie (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) (δ τ : ℝ) :
    ‖clockStep H τ δ τ - HamiltonianEvolution (clockHamiltonian H δ) τ‖ ≤
      τ ^ 2 / 2 * ‖pfComm (clockGenerator δ) (Matrix.blockDiagonal H)‖ := by
  simpa only [gen_exp, clockStep, clockHamiltonian] using
    lie_bound (Matrix.blockDiagonal H) (clockGenerator δ) (block_herm H hH) (gen_herm δ) τ

/-- The repeated physical step compares with the coupled evolution
at total time `L * τ` by summing the quadratic splitting bound. -/
theorem clock_lie_power (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (δ τ : ℝ) (L : ℕ) :
    ‖clockStep H τ δ τ ^ L - HamiltonianEvolution (clockHamiltonian H δ) ((L : ℝ) * τ)‖ ≤
      (L : ℝ) * (τ ^ 2 / 2 * ‖pfComm (clockGenerator δ) (Matrix.blockDiagonal H)‖) := by
  have hA := clock_step_unit H hH τ δ τ
  have hG : (clockHamiltonian H δ).IsHermitian := (block_herm H hH).add (gen_herm δ)
  have hB := hamiltonianEvolution_unitary hG τ
  rw [← pf_evolution_pow]
  exact (pf_unitary_power_error _ _ hA hB L).trans
    (mul_le_mul_of_nonneg_left (clock_lie H hH δ τ) (Nat.cast_nonneg L))

/-- Combining the commutator estimate with the repeated Lie product
yields the derivative-dependent bound for the physical split evolution. -/
theorem clock_lie_slope (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ)
    (τ : ℝ) (L : ℕ) :
    ‖clockStep H τ δ τ ^ L - HamiltonianEvolution (clockHamiltonian H δ) ((L : ℝ) * τ)‖ ≤
      (L : ℝ) * (τ ^ 2 / 2 * C) :=
  (clock_lie_power H hH δ τ L).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (clock_comm_norm H hδ hC hstep) (by positivity))
    (Nat.cast_nonneg L))

/-- Evolution by the coupled autonomous generator over the full
simulated time approximates the sequence of ideal system steps with the
shifted Gaussian clock. The bound charges the Lie split, sector window,
and cyclic transport errors separately. -/
theorem clock_coupled_error (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (ψ : QState ι) {δ σ C M : ℝ} (c : ZMod N) (r : ℕ) (m : ℤ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) (hbound : ∀ j, ‖H j‖ ≤ M) (L : ℕ) :
    let τ := (m : ℝ) * δ
    dist (toEuclidean_fromVec
      (HamiltonianEvolution (clockHamiltonian H δ) ((L : ℝ) * τ) *ᵥ
        TensorState ψ (gaussState δ σ c)))
      (toEuclidean_fromVec (TensorState (clockIdeal H τ c m ψ L)
        (gaussState δ σ (clockCenter c m L)))) ≤
      ((L : ℝ) * (τ ^ 2 / 2 * C) +
        ∑ j ∈ Finset.range L, (Real.sqrt (clockWindowError τ δ σ C M r) +
          Real.sqrt (clockMoveError δ σ (clockCenter c m j) m))) * ‖toEuclidean_fromVec ψ‖ := by
  let τ := (m : ℝ) * δ
  let U := clockStep H τ δ τ ^ L
  let W := HamiltonianEvolution (clockHamiltonian H δ) ((L : ℝ) * τ)
  let u := TensorState ψ (gaussState δ σ c)
  let v := TensorState (clockIdeal H τ c m ψ L) (gaussState δ σ (clockCenter c m L))
  change dist (toEuclidean_fromVec (W *ᵥ u)) (toEuclidean_fromVec v) ≤ _
  have hs : dist (toEuclidean_fromVec (W *ᵥ u)) (toEuclidean_fromVec (U *ᵥ u)) ≤
      (L : ℝ) * (τ ^ 2 / 2 * C) * ‖toEuclidean_fromVec ψ‖ := by
    rw [dist_comm, dist_eq_norm]
    change ‖WithLp.toLp 2 (U *ᵥ u) - WithLp.toLp 2 (W *ᵥ u)‖ ≤ _
    rw [← WithLp.toLp_sub, ← Matrix.sub_mulVec]
    refine (l2_norm_mulVec_fromVec_le (U - W) u).trans ?_
    rw [clock_input_norm ψ δ σ c]
    exact mul_le_mul_of_nonneg_right (clock_lie_slope H hH hδ hC hstep τ L) (norm_nonneg _)
  have hp := clock_gauss_power H hH τ ψ c r m hδ hσ hlo hhi hC hM hstep hbound L
  rw [add_mul]
  exact (dist_triangle _ (toEuclidean_fromVec (U *ᵥ u)) _).trans (add_le_add hs hp)

end Qatlib.Papers.DiscreteClock22.MainResults
