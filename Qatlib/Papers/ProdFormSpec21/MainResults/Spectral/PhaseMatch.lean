/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PhaseSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matched phases of actual segmented evolution
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}


/-- The chosen segment count controls the matched phase
bias in radians and the lost probability on the matched
eigenstate. The same effective Hamiltonian exponentiates to
both the physical step and its full repeated evolution. -/
theorem phase_matched {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hg : 0 < gap) (hε : 0 < ε) (he : ε ≤ t)
    (hδ : 0 < δ) (hd : δ ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N))
    (hL : (L:ℝ)*δ = t) (hl : HermitianLayers xs) (hx : LinearSize xs N K)
    (hu : Energies xs.sum e u) (hs : EnergyGap u {i} gap)
    (hc : Cancels xs (e i)) :
    ∃ (F : Matrix (Fin D) (Fin D) ℂ)
      (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
      (p : Fin D → ℝ) (j : Fin D),
      Effective (productStep δ xs) F δ ∧
      productStep δ xs ^ L = HamiltonianEvolution F t ∧ Energies F f p ∧
      |p j-u i| ≤ gap/2 ∧ t*|p j-u i| < ε ∧ 1-ε/(25*t) ≤ ‖⟪f j,e i⟫_ℂ‖^2 := by
  have ht := hε.trans_le he
  obtain ⟨hm,hb⟩ := phase_small hn hk hg hε he hd
  obtain ⟨F,hf,_,_,hshift⟩ := lemma_three hl hx hδ hm hb hu hg hs hc
  obtain ⟨f,p,hr,_⟩ := hf.2.2
  obtain ⟨j,hj,_,hbias⟩ := hshift f p hr
  have hp := (mul_le_mul_of_nonneg_left hbias ht.le).trans_lt (phase_bias hn hk hg hε ht hδ hd)
  refine ⟨F,f,p,j,hf,?_,hr,hj,hp,phase_overlap hn hk hg hε he hδ hd hl hx hu hs hf hr hj⟩
  rw [← hf.2.1,pf_evolution_pow,hL]

/-- The radians of a signed evolution phase expressed
in turns in the standard half-open interval. -/
def turns (x : ℝ) := Int.fract (x/(2*Real.pi))

/-- The turn convention preserves the original phase
for positive and negative energies, including exact wraps. -/
theorem turns_phase (x : ℝ) :
    Complex.exp (2*Real.pi*Complex.I*turns x) = phase x := by
  let y := x/(2*Real.pi)
  have hh : 2*Real.pi*Complex.I*(turns x:ℂ) =
      Complex.I*x - (⌊y⌋:ℂ)*(2*Real.pi*Complex.I) := by
    rw [show turns x = y - (⌊y⌋:ℝ) from rfl,Complex.ofReal_sub,Complex.ofReal_intCast]
    have he : 2*Real.pi*Complex.I*(y:ℂ) = Complex.I*x := by
      unfold y
      push_cast
      have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    rw [mul_sub,he,mul_comm _ (⌊y⌋:ℂ)]
  rw [hh,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one,phase]

/-- Physical eigenstates acquire the turn phases supplied
to the Fourier readout, without a grid hypothesis. -/
theorem energy_turns (he : Energies F e u) (t : ℝ) (i : Fin D) :
    ApplyGate (HamiltonianEvolution F t) (e i).ofLp =
      Complex.exp (2*Real.pi*Complex.I*turns (-t*u i)) • (e i).ofLp := by
  rw [turns_phase]
  exact congrArg WithLp.ofLp (eigenphase (he i) t)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
