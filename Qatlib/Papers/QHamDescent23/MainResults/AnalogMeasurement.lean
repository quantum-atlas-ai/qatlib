/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QHamDescent23.MainResults.HammingCompression
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time rescaling and measurement for Hamming-encoded descent

For a differentiable solution on the mesh, Hamming encoding and rescaling the
clock give the simulator solution with the corresponding rescaled Hamiltonian.
Measuring the simulator in the computational basis and decoding all the weights
reproduces the entire joint mesh distribution. The argument covers arbitrary
time profiles for the kinetic and diagonal potential terms, assuming solutions
and a Hermitian simulator Hamiltonian. It concerns ideal finite-dimensional
evolution. Hardware schedule constraints and physical embedding are outside its scope.
See [LengEtAl2023QHD], Theorem 4
([arXiv:2303.01471v1](https://arxiv.org/abs/2303.01471v1)).
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix Qatlib.Papers.QHamDescent23.MainResults
open Qatlib.Papers.QHamDescent23.MainResults.HammingEncoding

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QHamDescent23

/-- The mesh Hamiltonian with scheduled normalized ladder and diagonal potential terms.
The choice `-exp(ϕ)/(2*r)` and `exp(χ)` for the profiles gives the simulator
coefficients in (F.49) after time rescaling. -/
def meshHamiltonian {d r : ℕ} (f : Mesh d r → ℝ) (kinetic potential : ℝ → ℝ)
    (t : ℝ) : Matrix (Mesh d r) (Mesh d r) ℂ :=
  ((kinetic t : ℝ) : ℂ) • (∑ i, onRegister i (meshLadder r)) +
    ((potential t : ℝ) : ℂ) • diagonal (fun j => (f j : ℂ))

/-- The corresponding simulator Hamiltonian, using the normalized Pauli-X field and
the potential evaluated on decoded register configurations. -/
def registerHamiltonian {d r : ℕ} (f : Mesh d r → ℝ) (kinetic potential : ℝ → ℝ)
    (t : ℝ) : Matrix (Registers d r) (Registers d r) ℂ :=
  ((kinetic t : ℝ) : ℂ) • (∑ i, onRegister i (aPrime r)) +
    ((potential t : ℝ) : ℂ) • diagonal (fun b => (f (decode b) : ℂ))

/-- Differentiation of a time-dependent vector commutes with multiplication by a fixed matrix. -/
private theorem hasDerivAt_mulVec_fixed {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) {ψ : ℝ → Ket β} {v : Ket β} {t : ℝ}
    (h : HasDerivAt ψ v t) :
    HasDerivAt (fun s => A *ᵥ ψ s) (A *ᵥ v) t := by
  rw [hasDerivAt_pi]
  intro i
  simpa only [mulVec, dotProduct] using
    HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pi.mp h j).const_mul (A i j))

/-- Schrödinger trajectories for a common Hermitian Hamiltonian agree when their initial
vectors agree. The squared Hilbert-space norm of the difference has zero derivative. -/
private theorem schrodinger_eq {α : Type*} [Fintype α]
    (H : ℝ → Matrix α α ℂ) (ψ φ : ℝ → Ket α)
    (hH : ∀ t, (H t).IsHermitian)
    (hψ : ∀ t, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t)
    (hφ : ∀ t, HasDerivAt φ ((-Complex.I) • (H t *ᵥ φ t)) t)
    (h₀ : ψ 0 = φ 0) (t : ℝ) : ψ t = φ t := by
  let δ := fun s => ψ s - φ s
  have hd (s : ℝ) : HasDerivAt δ ((-Complex.I) • (H s *ᵥ δ s)) s := by
    have hv : (-Complex.I) • (H s *ᵥ δ s) =
        (-Complex.I) • (H s *ᵥ ψ s) - (-Complex.I) • (H s *ᵥ φ s) := by
      change (-Complex.I) • (H s *ᵥ (ψ s - φ s)) = _
      rw [mulVec_sub, smul_sub]
    rw [hv, hasDerivAt_pi]
    intro i
    simpa only [δ, Pi.sub_def] using
      ((hasDerivAt_pi.mp (hψ s) i).sub (hasDerivAt_pi.mp (hφ s) i))
  let B := fun s => bracket (δ s) (δ s)
  have hb (s : ℝ) : HasDerivAt B 0 s := by
    let v := (-Complex.I) • (H s *ᵥ δ s)
    have hsum : HasDerivAt B (bracket v (δ s) + bracket (δ s) v) s := by
      simpa only [B, bracket, Pi.mul_def, ← Finset.sum_add_distrib] using
        HasDerivAt.fun_sum (fun i _ =>
          ((hasDerivAt_pi.mp (hd s) i).star).mul (hasDerivAt_pi.mp (hd s) i))
    convert hsum using 1
    symm
    dsimp only [v]
    rw [bracket_smul_left, bracket_smul_right, bracket_mulVec_left_of_isHermitian (hH s)]
    simp
  have hz : Set.EqOn B (fun _ => (0 : ℂ)) Set.univ := by
    apply isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun s _ => (hb s).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (0 : ℂ)) (fun s _ => (hb s).deriv.trans (deriv_const s _).symm)
      (x := 0) (Set.mem_univ _)
    simp [B, δ, h₀, bracket]
  have hnorm : ∑ i, Complex.normSq (δ t i) = 0 := by
    have he := congrArg Complex.re (hz (Set.mem_univ t))
    simpa only [B, bracket, Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.zero_re] using he
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (δ t j))).mp hnorm i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((Complex.normSq_eq_zero).mp hi)

/-- For a mesh state and its encoding, every decoded diagonal observable has the same
expectation. -/
private theorem encoded_expectation {d r : ℕ} (x : Ket (Mesh d r)) (f : Mesh d r → ℂ) :
    let y := hammingEncoding d r *ᵥ x
    bracket y (diagonal (f ∘ decode) *ᵥ y) = bracket x (diagonal f *ᵥ x) := by
  classical
  dsimp only
  rw [mulVec_mulVec, hamming_diagonal_intertwines, ← mulVec_mulVec]
  rw [bracket_eq_dotProduct, bracket_eq_dotProduct, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hamming_encoding_adjoint_mul,
    Matrix.one_mulVec]

/-- At simulator time `T / λ`, each event on the decoded register configuration has
the same probability as the corresponding mesh event at time `T`. This includes
joint outcomes and all coordinate marginals. The simulator Hamiltonian uses the
same two profiles at time `λ*s`, with all energies multiplied by `λ`.
The initial simulator state is the encoding of the initial mesh state. -/
theorem decoded_probability_at_rescaled_time {d r : ℕ}
    (f : Mesh d r → ℝ) (kinetic potential : ℝ → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (ψ : ℝ → Ket (Mesh d r)) (φ : ℝ → Ket (Registers d r))
    (hH : ∀ t, (registerHamiltonian f kinetic potential t).IsHermitian)
    (hψ : ∀ t, HasDerivAt ψ ((-Complex.I) • (meshHamiltonian f kinetic potential t *ᵥ ψ t)) t)
    (hφ : ∀ s, HasDerivAt φ
      ((-Complex.I) • (((scale : ℂ) • registerHamiltonian f kinetic potential (scale * s)) *ᵥ φ s)) s)
    (h₀ : φ 0 = hammingEncoding d r *ᵥ ψ 0) (T : ℝ)
    (event : Mesh d r → Prop) [DecidablePred event] :
    (∑ b : Registers d r, if event (decode b) then Complex.normSq (φ (T / scale) b) else 0) =
      ∑ j : Mesh d r, if event j then Complex.normSq (ψ T j) else 0 := by
  classical
  let V := hammingEncoding d r
  let H := fun s => (scale : ℂ) • registerHamiltonian f kinetic potential (scale * s)
  let e := fun s => V *ᵥ ψ (scale * s)
  have hinter (t : ℝ) : registerHamiltonian f kinetic potential t * V =
      V * meshHamiltonian f kinetic potential t := by
    unfold registerHamiltonian meshHamiltonian
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sum_mul, Matrix.mul_sum, V, hamming_transverse_intertwines]
    rw [show (fun b => (f (decode b) : ℂ)) = (fun j => (f j : ℂ)) ∘ decode from rfl,
      hamming_diagonal_intertwines]
  have he (s : ℝ) : HasDerivAt e ((-Complex.I) • (H s *ᵥ e s)) s := by
    have hlin : HasDerivAt (fun x : ℝ => scale * x) scale s := by
      simpa using (hasDerivAt_id s).const_mul scale
    have hv :
        (-Complex.I) • (H s *ᵥ e s) =
          scale • (V *ᵥ ((-Complex.I) •
            (meshHamiltonian f kinetic potential (scale * s) *ᵥ ψ (scale * s)))) := by
      simp only [H, e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul, hinter,
        Matrix.smul_mulVec]
      funext b
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      ring
    rw [hv]
    exact (hasDerivAt_mulVec_fixed V (hψ (scale * s))).scomp s hlin
  have hherm (s : ℝ) : (H s).IsHermitian := by
    change ((scale : ℂ) • registerHamiltonian f kinetic potential (scale * s))ᴴ = _
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hH _).eq]
  have hs := schrodinger_eq H φ e hherm hφ he (by simpa [e, V] using h₀) (T / scale)
  have htime : scale * (T / scale) = T := by field_simp [hscale.ne']
  have hstate : φ (T / scale) = V *ᵥ ψ T := by simpa only [e, htime] using hs
  rw [hstate]
  have hmeasure := congrArg Complex.re
    (encoded_expectation (ψ T) (fun k => if event k then 1 else 0))
  simpa [V, bracket, Complex.re_sum, Complex.star_def, Matrix.mulVec_diagonal, Function.comp_def,
    Pi.mul_apply, mul_ite, apply_ite Complex.re, ← Complex.normSq_eq_conj_mul_self] using hmeasure

end Qatlib.Papers.QHamDescent23
