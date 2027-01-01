/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Tetrahedral
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Quartic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residuals of embedded real vectors

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open CubicSpectrum
variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- Real coordinates as complex amplitudes in equation (6). -/
def complexify (u : Fin 4 → ℝ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun i => (u i:ℂ)

/-- The full graph embedding of a real column of the shell Hamiltonian. -/
def embed (w : JohnsonVertex n 3) (u : Fin 4 → ℝ) : Vec n 3 :=
  Layers.lift w (complexify u)

/-- Matrix multiplication commutes with complexification. -/
theorem map_vec (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) :
    op (M.map Complex.ofReal) (complexify u) = complexify (M.mulVec u) := by
  ext i
  rw [at_vertex]
  change _ = ((M.mulVec u i:ℝ):ℂ)
  simp only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Matrix.map_apply]
  rfl

/-- The physical Hamiltonian acts on the columns by (6). -/
theorem action_real (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) (u : Fin 4 → ℝ) :
    op (search w γ) (embed w u) = embed w ((FourDefs.hamiltonian γ n).mulVec u) := by
  rw [embed,Layers.drive hn,Layers.exact_matrix hn,map_vec]
  rfl

/-- The residual for a spectral pencil is preserved with its sign. -/
theorem pencil_action (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ x : ℝ) (u : Fin 4 → ℝ) :
    (x:ℂ) • embed w u - op (search w γ) (embed w u) =
      embed w ((Matrix.scalar (Fin 4) x - FourDefs.hamiltonian γ n).mulVec u) := by
  rw [action_real hn,embed,embed,embed,← map_smul,← map_sub]
  apply congrArg (Layers.lift w)
  ext i
  rw [PiLp.sub_apply,PiLp.smul_apply]
  simp only [complexify,WithLp.ofLp_toLp,Matrix.sub_mulVec,Matrix.scalar_apply,
    Matrix.mulVec_diagonal,Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_mul,smul_eq_mul]

/-- No nonzero real column is lost. -/
theorem injective (hn : 6 ≤ n) (w : JohnsonVertex n 3) {u : Fin 4 → ℝ}
    (hu : u ≠ 0) : embed w u ≠ 0 := by
  intro h
  have hc : complexify u = 0 :=
    norm_eq_zero.mp ((Layers.norm_lift hn w (complexify u)).symm.trans
      ((congrArg norm h).trans norm_zero))
  apply hu
  ext i
  exact Complex.ofReal_eq_zero.mp (congrArg (fun f : EuclideanSpace ℂ (Fin 4) => f i) hc)

/-- The central column embeds as exactly the marked vertex. -/
theorem origin (w : JohnsonVertex n 3) :
    embed w (fun i => if i = 0 then 1 else 0) = ket w := by
  have h : complexify (fun i => if i = 0 then 1 else 0) = ket 0 := by
    ext i
    rw [ket_at]
    by_cases h : i = 0 <;> simp [complexify,h]
  rw [embed,h]
  exact Qatlib.Papers.Connectivity14.MainResults.Physical.singleton
    (Layers.marked w) (Layers.size_zero w)

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
