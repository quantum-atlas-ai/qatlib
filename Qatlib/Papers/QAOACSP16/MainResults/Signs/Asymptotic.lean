/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Signs.Two
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.KernelLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite and asymptotic Max-2XOR bounds

Here D is the number of other constraints allowed at each
endpoint. The limiting coefficient is attained at g = 1.
The quantitative finite-degree guarantee retains the sine and
cosine factors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Signs

open PredicateFour.CSPModel PredicateFour.FamilySupport
open Qatlib.Papers.QAOADepthCut22.MainResults.Message
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Filter Topology

/-- One signed edge with both residual degrees equal to D. -/
def benchmark (D : ℕ) (γ : ℝ) := Real.sin γ * Real.cos γ ^ D / 2

/-- The scaled leading coefficient of Eq. (3.9). -/
def leading (g : ℝ) := g * Real.exp (-(1/2)*g^2) / 2

/-- Exact limit at any fixed value of g. -/
theorem benchmark_limit (g : ℝ) :
    Tendsto (fun D : ℕ => Real.sqrt D * benchmark D (g / Real.sqrt D)) atTop (𝓝 (leading g)) := by
  have h : Tendsto (fun D : ℕ => (Real.cos (g / Real.sqrt D) : ℂ)^D) atTop
      (𝓝 (Complex.exp (-(1/2:ℂ)*(g:ℂ)^2))) := by
    apply (Complex.tendsto_one_add_pow_exp_of_tendsto (cosine_difference g)).congr
    intro D
    simp
  have h' : Tendsto (fun D : ℕ => Real.cos (g / Real.sqrt D)^D) atTop
      (𝓝 (Real.exp (-(1/2)*g^2))) := by
    have hr := (Complex.continuous_re.tendsto _).comp h
    rw [show (-(1/2:ℂ)*(g:ℂ)^2) = (↑(-(1/2:ℝ)*g^2) : ℂ) by push_cast;rfl,
      ← Complex.ofReal_exp,Complex.ofReal_re] at hr
    simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.ofReal_re] using hr
  apply (((sine_kernel_limit g).mul h').div_const 2).congr
  intro D
  unfold benchmark
  ring

/-- Maximization of the asymptotic coefficient in (3.10). -/
theorem optimum :
    leading 1 = 1 / (2*Real.sqrt (Real.exp 1)) ∧ ∀ g, leading g ≤ leading 1 := by
  have h : Real.sqrt (Real.exp 1) = Real.exp (1/2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (1/2)).le,sq,← Real.exp_add,
      show (1/2:ℝ)+1/2=1 by norm_num]
  constructor
  · rw [leading,h,one_pow,mul_one,Real.exp_neg]
    ring
  · intro g
    have he : g ≤ Real.exp ((g^2-1)/2) :=
      le_trans (by nlinarith [sq_nonneg (g-1)]) (Real.add_one_le_exp _)
    unfold leading
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,one_mul]
    congr 1
    ring

/-- Any strictly smaller constant is a finite-degree guarantee
for all sufficiently large D at the chosen scale. -/
theorem benchmark_eventual {g a : ℝ} (hg : 0 ≤ g) (ha : a < leading g) :
    ∀ᶠ D : ℕ in atTop, g / Real.sqrt D ∈ Set.Icc (0:ℝ) 1 ∧
      a / Real.sqrt D < benchmark D (g / Real.sqrt D) := by
  have ht : Tendsto (fun D : ℕ => Real.sqrt D) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop g),
    (benchmark_limit g).eventually (Ioi_mem_nhds ha)] with D hd hx hy
  exact ⟨⟨by positivity,(div_le_one (by positivity)).mpr hx⟩,
    (div_lt_iff₀' (by positivity)).mpr hy⟩

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
variable (H : Fin m → Finset V) (hm : 0 < m) (hn : ∀ i, (H i).Nonempty)
variable (hw : ∀ i, (H i).card = 2)
variable (hd : ∀ v, (Finset.univ.filter fun j => v ∈ H j).card ≤ D+1)
variable {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1)
include hw in
/-- Regular incidence realizes the finite benchmark at every phase angle. -/
theorem edge_regular (hr : ∀ v, (Finset.univ.filter fun j => v ∈ H j).card = D+1)
    (i : Fin m) (γ : ℝ) : excessMean H hm hn i (Real.pi/8) γ = benchmark D γ := by
  obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp (hw i)
  have hp (w : V) (hw' : w ∈ H i) : additional H i w = D := by
    rw [additional,Finset.card_erase_of_mem (by simp [hw']),hr]
    omega
  rw [edge_mean H hm hn i γ huv he,benchmark,hp u (by simp [he]),hp v (by simp [he])]
  ring

include hw hd hγ

/-- Uniform finite lower bound on the signed edge improvement. -/
theorem edge_lower (i : Fin m) : benchmark D γ ≤ excessMean H hm hn i (Real.pi/8) γ := by
  obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp (hw i)
  have hs : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ.1
    (by linarith [hγ.2,Real.two_le_pi])
  have hc : 0 ≤ Real.cos γ :=
    le_trans (by nlinarith [hγ.1,hγ.2]) Real.one_sub_sq_div_two_le_cos
  have hp (w : V) (hw' : w ∈ H i) : Real.cos γ^D ≤ Real.cos γ^additional H i w := by
    apply pow_le_pow_of_le_one hc (Real.cos_le_one _)
    rw [additional,Finset.card_erase_of_mem (by simp [hw'])]
    have := hd w
    omega
  rw [edge_mean H hm hn i γ huv he,benchmark]
  have hu := hp u (by simp [he])
  have hv := hp v (by simp [he])
  linarith [mul_le_mul_of_nonneg_left (add_le_add hu hv) hs]

/-- The total score in (3.11)–(3.12), with its finite-degree lower
bound averaged over independently sampled signs. -/
theorem count_lower :
    (1/2 + benchmark D γ) * m ≤
      (xorFamily m hm H).instanceLaw.expect
        ((xorSelection H hm hn).output (Real.pi/8) γ) := by
  let F := xorFamily m hm H
  let T := xorSelection H hm hn
  have he : F.instanceLaw.expect (T.advantage (Real.pi/8) γ) =
      ∑ i, excessMean H hm hn i (Real.pi/8) γ := by
    rw [funext (T.advantage_sum (Real.pi/8) γ),expect_sum]
    rfl
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => edge_lower H hm hn hw hd hγ i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← he,
    Selection.average_advantage] at hl
  have hbase : F.muFamily = 1/2 := xorFamily_muFamily m hm H hn
  rw [hbase] at hl
  change (m:ℝ) * _ ≤ _ - 1/2 * m at hl
  change _ ≤ F.instanceLaw.expect (T.output (Real.pi/8) γ)
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.Signs
