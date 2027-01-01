/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.HermitianMoments
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.ElementaryCommutation
import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial fluctuations of the open transverse-field Ising example

The example below Eq. (44) of [GluzaEtAl2024ImagDBrak] uses a chain
of `m+1` qubits and `m` terms. The final qubit has no separate X field.
Each summand squares to twice the identity, so two is an upper bound
and the exact operator norm is `√2`. The plus product state has initial
energy and variance both equal to `m`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.IsingExample

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.CircuitImpl.MultiControl
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The interaction on an edge of the open chain. -/
def bond (i : Fin m) : Matrix (Reg (m+1)) (Reg (m+1)) ℂ :=
  wireGate _ i.castSucc PauliZ * wireGate _ i.succ PauliZ

/-- The term `Zᵢ Zᵢ₊₁ + Xᵢ` exactly as grouped in the example. -/
def term (i : Fin m) : Matrix (Reg (m+1)) (Reg (m+1)) ℂ :=
  bond i + wireGate _ i.castSucc PauliX

/-- Hamiltonian of the open chain on `m+1` qubits, allowing `m=0`. -/
def chain (m : ℕ) : Matrix (Reg (m+1)) (Reg (m+1)) ℂ :=
  ∑ i : Fin m, term i

private theorem distinct (i : Fin m) : i.castSucc ≠ i.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

private theorem x_adj : PauliXᴴ = PauliX := pauli_adjoint 1
private theorem x_sq : PauliX * PauliX = 1 := pauli_involution 1

private theorem xz : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;> simp [PauliX, permMatrix, PauliZ]

private theorem bond_adj (i : Fin m) : (bond i)ᴴ = bond i := by
  rw [bond, Matrix.conjTranspose_mul, wireGate_conjTranspose, wireGate_conjTranspose,
    pauliZ_conjTranspose, source_wireGate_commute _ _ (distinct i).symm]

private theorem bond_sq (i : Fin m) : bond i * bond i = 1 := by
  rw [bond, Matrix.mul_assoc, ← Matrix.mul_assoc (wireGate _ i.succ PauliZ),
    source_wireGate_commute _ _ (distinct i).symm, Matrix.mul_assoc,
    wireGate_mul, pauliZ_mul_self, wireGate_one, Matrix.mul_one, wireGate_mul,
    pauliZ_mul_self, wireGate_one]

private theorem anticommute (i : Fin m) :
    wireGate _ i.castSucc PauliX * bond i = -(bond i * wireGate _ i.castSucc PauliX) := by
  have h : wireGate _ i.castSucc PauliX * wireGate _ i.castSucc PauliZ =
      -(wireGate _ i.castSucc PauliZ * wireGate _ i.castSucc PauliX) := by
    rw [wireGate_mul, wireGate_mul, xz]
    ext x y
    rw [wireGate_apply, Matrix.neg_apply, Matrix.neg_apply, wireGate_apply]
    split <;> simp
  rw [bond, ← Matrix.mul_assoc, h, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    source_wireGate_commute _ _ (distinct i) PauliX PauliZ]

/-- Each source summand is Hermitian on the full register. -/
theorem term_hermitian (i : Fin m) : (term i).IsHermitian := by
  rw [Matrix.IsHermitian, term, Matrix.conjTranspose_add, bond_adj,
    wireGate_conjTranspose, x_adj]

/-- The full Hamiltonian is Hermitian even for a one-site chain. -/
theorem chain_hermitian (m : ℕ) : (chain m).IsHermitian := by
  rw [Matrix.IsHermitian, chain, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (term_hermitian i).eq

/-- Anticommutation removes both cross products from the square. -/
theorem term_square (i : Fin m) :
    term i * term i = (2 : ℂ) • (1 : Matrix (Reg (m+1)) (Reg (m+1)) ℂ) := by
  rw [term, add_mul, mul_add, mul_add, bond_sq, anticommute, wireGate_mul, x_sq, wireGate_one,
    two_smul]
  abel

/-- The literal norm equality in the example overestimates the actual
operator norm. Its use as a uniform upper bound remains valid. -/
theorem term_norm (i : Fin m) : ‖term i‖ = Real.sqrt 2 ∧ ‖term i‖ < 2 := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (term i)
  rw [(term_hermitian i).eq, term_square, norm_smul, norm_one, mul_one, ← sq] at hn
  norm_num at hn
  have he : ‖term i‖ = Real.sqrt 2 := by rw [hn, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨he, he.trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))⟩

/-- The uniform vector used below is the exact tensor product of single-site
plus states in the register's computational coordinates. -/
theorem uniform_tensor (n : ℕ) (x : Reg n) : Uniform (Reg n) x = ∏ i, Plus (x i) := by
  rw [← applyGate_hadamardN_ket_zero]
  change (HadamardN n *ᵥ Ket (ZeroStr n)) x = _
  simp [hadamardN_mulVec_ket_zero, Plus, hadamard_apply_false]

private theorem x_uniform {n : ℕ} (i : Fin n) :
    wireGate n i PauliX *ᵥ Uniform (Reg n) = Uniform (Reg n) := by
  funext x
  let y := Function.update x i (!x i)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · have h : ∀ k : Fin n, k ≠ i → x k = y k := by
      intro k hk
      simp [y, hk]
    rw [wireGate_apply, ite_eq_left h]
    simp [y, PauliX, permMatrix, Uniform]
  · intro z _ hne
    rw [wireGate_apply]
    split
    next h =>
      have hz : x i ≠ !z i := by
        intro hi
        apply hne
        funext k
        by_cases hk : k = i
        · subst k
          simp [y, hi]
        · simpa [y, hk] using (h k hk).symm
      simp [PauliX, permMatrix, hz]
    next => simp
  · simp

private theorem move {n : ℕ} {A : Matrix (Reg n) (Reg n) ℂ} (hA : Aᴴ = A)
    (u v : Reg n → ℂ) : vdot (A *ᵥ u) v = vdot u (A *ᵥ v) := by
  change star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ A *ᵥ v
  rw [Matrix.star_mulVec, hA, Matrix.dotProduct_mulVec]

private theorem swap_zero {n : ℕ} {u v : Reg n → ℂ} (h : vdot u v = 0) :
    vdot v u = 0 := by
  change star v ⬝ᵥ u = 0
  rw [Matrix.star_dotProduct, show star u ⬝ᵥ v = 0 from h, star_zero]

private theorem orthogonal (i : Fin m) (v : Reg (m+1) → ℂ)
    (hv : wireGate _ i.castSucc PauliX *ᵥ v = v) :
    vdot (bond i *ᵥ Uniform (Reg (m+1))) v = 0 := by
  let u := bond i *ᵥ Uniform (Reg (m+1))
  have hu : wireGate _ i.castSucc PauliX *ᵥ u = -u := by
    unfold u
    rw [mulVec_mulVec, anticommute, neg_mulVec, ← mulVec_mulVec, x_uniform]
  have hx : (wireGate _ i.castSucc PauliX)ᴴ = wireGate _ i.castSucc PauliX := by
    rw [wireGate_conjTranspose, x_adj]
  have he := move hx u v
  rw [hu, hv] at he
  change star (-u) ⬝ᵥ v = star u ⬝ᵥ v at he
  rw [star_neg, neg_dotProduct] at he
  exact neg_eq_self.mp he

private theorem different_bonds (i j : Fin m) (hij : i < j) :
    vdot (bond i *ᵥ Uniform (Reg (m+1))) (bond j *ᵥ Uniform (Reg (m+1))) = 0 := by
  have h₁ : i.castSucc ≠ j.castSucc := ne_of_lt hij
  have h₂ : i.castSucc ≠ j.succ := ne_of_lt (Nat.lt_succ_of_lt hij)
  apply orthogonal
  rw [mulVec_mulVec, bond, ← Matrix.mul_assoc, source_wireGate_commute _ _ h₁,
    Matrix.mul_assoc, source_wireGate_commute _ _ h₂, ← Matrix.mul_assoc, ← mulVec_mulVec,
    x_uniform]

private theorem uniform_state (n : ℕ) : IsState (Uniform (Reg n)) := by
  simpa only [IsState, normSq, Complex.normSq_eq_norm_sq, Normalized] using
    normalized_uniform (I := Reg n) Fintype.card_pos

private theorem uniform_self (n : ℕ) :
    vdot (Uniform (Reg n)) (Uniform (Reg n)) = 1 := by
  rw [vdot_self, show normSq (Uniform (Reg n)) = 1 from uniform_state n, Complex.ofReal_one]

private theorem bond_pair (i j : Fin m) :
    let ψ := Uniform (Reg (m+1))
    vdot (bond i *ᵥ ψ) (bond j *ᵥ ψ) = if i = j then 1 else 0 := by
  intro ψ
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right h.ne]
    exact different_bonds i j h
  · subst j
    rw [ite_eq_left rfl, move (bond_adj i), mulVec_mulVec, bond_sq, one_mulVec]
    exact uniform_self _
  · rw [ite_eq_right h.ne']
    exact swap_zero (different_bonds j i h)

private theorem term_mean (i : Fin m) :
    let ψ := Uniform (Reg (m+1))
    star ψ ⬝ᵥ term i *ᵥ ψ = 1 := by
  intro ψ
  have h : star ψ ⬝ᵥ bond i *ᵥ ψ = 0 := swap_zero (orthogonal i ψ (x_uniform _))
  change star ψ ⬝ᵥ (bond i + wireGate _ i.castSucc PauliX) *ᵥ ψ = 1
  rw [Matrix.add_mulVec, show wireGate _ i.castSucc PauliX *ᵥ ψ = ψ from x_uniform _,
    dotProduct_add, h, zero_add]
  exact uniform_self _

private theorem term_pair (i j : Fin m) :
    let ψ := Uniform (Reg (m+1))
    star (term i *ᵥ ψ) ⬝ᵥ term j *ᵥ ψ = (if i = j then 1 else 0) + 1 := by
  intro ψ
  have h₁ : star (bond i *ᵥ ψ) ⬝ᵥ ψ = 0 := orthogonal i ψ (x_uniform _)
  have h₂ : star ψ ⬝ᵥ bond j *ᵥ ψ = 0 := swap_zero (orthogonal j ψ (x_uniform _))
  have h (l : Fin m) : term l *ᵥ ψ = bond l *ᵥ ψ + ψ := by
    rw [term, Matrix.add_mulVec, show wireGate _ l.castSucc PauliX *ᵥ ψ = ψ from x_uniform _]
  rw [h, h, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    h₁, h₂, add_zero, zero_add, show star ψ ⬝ᵥ ψ = 1 from uniform_self _]
  exact congrArg (· + 1) (bond_pair i j)

/-- For the product of `m+1` plus states, both the energy and the variance
of the printed chain are `m`. This includes the empty sum at one site. -/
theorem initial_moments (m : ℕ) :
    let ψ := Uniform (Reg (m+1))
    IsState ψ ∧ expVal (chain m) ψ = (m:ℂ) ∧ matrixVariance (chain m) ψ = (m:ℝ) := by
  intro ψ
  have he : expVal (chain m) ψ = (m:ℂ) := by
    change star ψ ⬝ᵥ chain m *ᵥ ψ = _
    unfold ψ
    simp only [chain, Matrix.sum_mulVec, dotProduct_sum, term_mean]
    simp
  have h₂ : expVal (chain m * chain m) ψ = (m:ℂ) + (m:ℂ)^2 := by
    rw [expVal, ← mulVec_mulVec, ← move (chain_hermitian m).eq]
    change star (chain m *ᵥ ψ) ⬝ᵥ chain m *ᵥ ψ = _
    unfold ψ
    simp only [chain, Matrix.sum_mulVec, star_sum, sum_dotProduct, dotProduct_sum,
      term_pair, Finset.sum_add_distrib]
    simp [pow_two]
  refine ⟨uniform_state _, he, ?_⟩
  rw [matrixVariance, he, h₂]
  simp [pow_two]

end Qatlib.Papers.ImagDBrak24.MainResults.IsingExample
