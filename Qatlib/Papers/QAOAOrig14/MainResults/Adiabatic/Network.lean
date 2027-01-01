/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Diagonal
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Perron
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Cube

@[expose] public section

/-!
# Simplicity under interpolation with a diagonal score

Adding any real diagonal and scaling a connected mixer by a positive
number leaves a connected positive off-diagonal graph.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

variable {G : SimpleGraph ι} [Nonempty ι]

/-- A connected walk plus any diagonal score has a simple top eigenvalue
as long as its positive walk coefficient has not reached zero. -/
theorem simple_mix (ha : Aᴴ = A) (hc : G.Connected)
    (hw : ∀ i j, ∃ w : ℝ, 0 ≤ w ∧ A i j = (w:ℂ) ∧ (G.Adj i j → 0 < w))
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    SimpleTop (op (r • A + t • table c)) := by
  have he (i j : ι) (h : i ≠ j) :
      ∃ w : ℝ, 0 ≤ w ∧ (r • A + t • table c) i j = (w:ℂ) ∧
        (G.Adj i j → 0 < w) := by
    obtain ⟨w,hw₀,hw₁,hp⟩ := hw i j
    refine ⟨r*w,by positivity,?_,fun h' => mul_pos hr (hp h')⟩
    simp [table,h,hw₁,Complex.real_smul]
  refine simple_of_connected ?_ ?_ hc ?_
  · have ht : (table c)ᴴ = table c := by simp [table,diagonal_conjTranspose]
    simp [conjTranspose_smul,ha,ht]
  · intro i j hij
    obtain ⟨w,h₁,h₂,_⟩ := he i j hij
    exact ⟨w,h₁,h₂⟩
  · intro i j hij
    obtain ⟨w,_,h₂,h₃⟩ := he i j hij.ne
    rw [h₂]
    exact_mod_cast (h₃ hij).ne'

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [DecidableEq V] [Fintype V]

/-- For every Boolean objective the linear schedule has a simple largest
eigenvalue at every rescaled time before one, including time zero. -/
theorem cube_simple (c : (V → Bool) → ℝ) (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
    SimpleTop (line (op (mixer V)) (op (driver c)) s) := by
  rw [line_op]
  exact simple_mix mixer_hermitian (cube_connected V) (mixer_weight V)
    c (sub_pos.mpr hs.2) s

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
