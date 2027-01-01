/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evolution from the uniform state on all n+1 bits

Intertwining and uniqueness identify the full ordered propagator with
the embedded sector solution. The indexing of the root is kept fixed
throughout, including the two different cost branches.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open LinearEvolution Real
open Qatlib.Papers.SwitchAdiab12.MainResults
open scoped Matrix.Norms.L2Operator

/-- Uniform initial state with one equal amplitude on each full string. -/
def flat (n : ℕ) : Full n :=
  WithLp.toLp 2 (fun _ => (√((1/2:ℝ)^(n+1)):ℂ))

private theorem uniform_real (n : ℕ) :
    Coherent.state n (π/2) = QuantumSpike.base n (1/2) := by
  funext i
  apply (sq_eq_sq₀ ?_ ?_).mp
  · rw [Coherent.state,amplitude_sq,prob_cos,cos_pi_div_two,sub_zero,mul_one,
      QuantumSpike.base,QuantumSpike.dress,mul_one,
      QuantumSpike.root_sq (by constructor <;> norm_num) (by omega)]
  · rw [Coherent.state,amplitude,show π/2/2 = π/4 by ring,
      sin_pi_div_four,cos_pi_div_four]
    positivity
  · rw [QuantumSpike.base,QuantumSpike.dress,mul_one]
    exact sqrt_nonneg _

/-- Every string receives the same amplitude under expansion of
the initial spin vector. -/
theorem flat_eq (n : ℕ) : expand n (ket (uniform n)) = flat n := by
  have h (a : Fin 2) : slice (ket (uniform n)) a =
      ((√(1/2:ℝ)):ℂ) • QuantumSpike.initial n := by
    apply WithLp.ofLp_injective
    funext i
    change (↑(√(1/2:ℝ)*Coherent.state n (π/2) i):ℂ) =
      (√(1/2:ℝ):ℂ) * (QuantumSpike.base n (1/2) i:ℂ)
    rw [uniform_real,Complex.ofReal_mul]
  apply WithLp.ofLp_injective
  funext z
  rcases z with ⟨a,z⟩
  rw [expand_apply,h,map_smul,WeightSector.initial_eq]
  change (√(1/2:ℝ):ℂ) * (√((1/2:ℝ)^n):ℂ) = (√((1/2:ℝ)^(n+1)):ℂ)
  rw [pow_succ,Real.sqrt_mul (by positivity),Complex.ofReal_mul,mul_comm]

/-- Full physical Hamiltonian on the ordinary computational bit basis. -/
def whole (n : ℕ) (d s : ℝ) := lift (fullMatrix n d s)

/-- Evolution on all bit strings at interpolation parameter s. -/
def wholeRun (n : ℕ) (d T : ℝ) := Evolution.state (whole n d) T (flat n)

/-- The full interpolation uses exactly the same linear schedule. -/
theorem full_affine (n : ℕ) (d s : ℝ) : fullMatrix n d s =
    (1-s) • fullMatrix n d 0 + s • fullMatrix n d 1 := by
  ext ⟨i,z⟩ ⟨j,y⟩
  by_cases h : i = j <;> by_cases hz : z = y <;>
    simp [fullMatrix,blocks,WeightSector.full,h,hz] <;> ring

/-- Continuity of the physical interpolation on the full space. -/
theorem whole_continuous (n : ℕ) (d : ℝ) : Continuous (whole n d) := by
  have he : whole n d = fun t : ℝ =>
      (1-t) • lift (fullMatrix n d 0) + t • lift (fullMatrix n d 1) := by
    funext t
    rw [whole,full_affine,lift_add,lift_scale,lift_scale]
  rw [he]
  fun_prop

/-- Full evolution from the uniform input is exactly the expanded
sector solution. This holds for arbitrary real root multipliers. -/
theorem evolution_full (n : ℕ) (d T s : ℝ) :
    wholeRun n d T s = expand n (run n d T s) := by
  let ψ := fun t => expand n (run n d T t)
  have hd (t : ℝ) : HasDerivAt ψ ((-Complex.I*(T:ℂ)) • whole n d t (ψ t)) t := by
    have h := ((expand n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (Evolution.state_derivative (generator_continuous n d) T (ket (uniform n)) t)
    change HasDerivAt ψ (expand n ((-Complex.I*(T:ℂ)) •
      generator n d t (run n d T t))) t at h
    rw [map_smul,← expand_action] at h
    exact h
  have h := Evolution.determined (whole_continuous n d)
    (fun t => lift_self (full_hermitian n d t)) hd s
  have h₀ : ψ 0 = flat n := by
    unfold ψ run
    rw [Evolution.state_initial (generator_continuous n d),flat_eq]
  rw [h₀] at h
  exact h.symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
