/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialOrder
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RelativeBound
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AdiabaticConditions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sum in Proposition 1 directly from the two physical paths

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}
open PhaseCircuit

/-- For the linear path, the expression in (22) contains just two endpoint
contributions and the square of the constant derivative. -/
theorem linear_budget (ht : 0 < t) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖) :
    pathBudget t (fun _ => G-F) (fun _ => 0) (fun _ => gap) ≤ 9*‖F-G‖^2/(t*gap^3) := by
  rw [path_budget_eq]
  simp only [pathRate,norm_zero,zero_div,zero_add,intervalIntegral.integral_const,
    sub_zero,one_smul,norm_sub_rev G F]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg (F-G))]

/-- No postulate on the commutator derivatives is needed to control the full
effective-path functional throughout Proposition 1's short-step domain. -/
theorem split_budget (hf : F.IsHermitian) (hg : G.IsHermitian) (hm : 0 < m)
    (ht : 0 < t) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖)
    (hs : Timing.rate F G*t < (m:ℝ)/4) (he : EffectivePath F G (t/m) K)
    (hh : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt K (K₁ s) s ∧ HasDerivAt K₁ (K₂ s) s) :
    pathBudget t K₁ K₂ (fun _ => gap) ≤ 14*‖F-G‖^2/(t*gap^3) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hy : 0 < t/m := by positivity
  have hb : radius F G*(t/m) < 1/4 := by
    apply short hy
    rw [← mul_div_assoc,div_lt_iff₀ hm']
    linarith only [hs]
  have hc := common hf hg hy hb he hh m gap
  have hu := (scale hf hg hm' hy hb hl hd).2
  rw [mul_div_cancel₀ _ hm'.ne'] at hc hu
  exact hc.trans_le hu

/-- The path comparison of (34) yields (35), with an explicit constant, under both
relative conditions and the common gap bound. The step order and the sampled products
in this conclusion are the ones that are actually executed. -/
theorem physical_sum (hf : F.IsHermitian) (hg : G.IsHermitian)
    {A B : ℝ → Matrix (Fin D) (Fin D) ℂ} (hm : 0 < m)
    (ht : 0 < t) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖)
    (hs : (‖F‖+3*‖F-G‖/2)*t < (m:ℝ)/4)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, EnergyGap (drive_hermitian hf hg s).eigenvalues {i} gap)
    (hk : ∀ s, (K s).IsHermitian) (hp : EffectivePath F G (t/m) K)
    (hr : SmoothGap hk i K₁ K₂ (fun _ => gap))
    (hu : Propagates (drive F G) A t) (hv : Propagates K B t)
    (h₁ : Discretized (A 1) (idealSweep F G t m) (level hf i) (level hg i))
    (h₂ : Discretized (B 1) (sampled K t m) (level hf i) (level hg i)) :
    totalTrotterError (idealSweep F G t m) (splitSweep F G t m) (level hf i) ≤
      184*‖F-G‖^2/(t*gap^3) := by
  obtain ⟨hx,hy⟩ := effective_lines hf hg ht hm hk hp (short_pulse hm hs) i
  have he := relative_bound (η:=fun _ => gap) hf hg ht hm continuousOn_const
    (fun s h => ⟨hl,ha s h⟩) hk hp hr hx hy hu hv h₁ h₂
  have hb := split_budget hf hg hm ht hl hd hs hp
    (K₁:=K₁) (K₂:=K₂) (fun s h => ⟨(hr.2.2 s h).1,(hr.2.2 s h).2.1⟩)
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add (linear_budget ht hl hd) hb)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
