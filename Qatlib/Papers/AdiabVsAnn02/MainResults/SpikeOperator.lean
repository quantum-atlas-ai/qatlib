/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The spike Hamiltonian in binomial coordinates

No comparison is made to a continuum differential equation.
The finite operator has the binomial generator and a nonnegative
diagonal term at the precise spike layer.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Finset Matrix Set
variable {n : ℕ} {d s : ℝ}

/-- Extra energy at the single exceptional weight. -/
def wall (n : ℕ) (s : ℝ) (w : ℕ) := if w=n/4 then s*((n:ℝ)-w) else 0

/-- Conjugated Hamiltonian with the full offset and spike retained. -/
def operator (n : ℕ) (d s : ℝ) (f : ℕ → ℝ) (w : ℕ) :=
  offset n d s*f w + scale d s*generator n (bias d s) f w + wall n s w*f w

private theorem upper_row (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1)
    (f : ℕ → ℝ) (i : Fin (n+1)) :
    (1-s)*d*(upper n *ᵥ dress n (bias d s) f) i =
      root n (bias d s) i.val*scale d s*((n:ℝ)-i.val)*bias d s*f (i.val+1) := by
  rw [upper_apply]
  split
  · rename_i h
    rw [← upward hd hs h]
    unfold dress
    ring
  · rename_i h
    have he : i.val=n := by omega
    rw [he,sub_self]
    ring

private theorem lower_row (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1)
    (f : ℕ → ℝ) (i : Fin (n+1)) :
    (1-s)*d*((upper n)ᵀ *ᵥ dress n (bias d s) f) i =
      root n (bias d s) i.val*scale d s*i.val*(1-bias d s)*f (i.val-1) := by
  rcases i with ⟨_|w,hi⟩
  · simp [mulVec,dotProduct,upper]
  · have hu := downward hd hs (by omega : w < n)
    let j : Fin (n+1) := ⟨w,by omega⟩
    have he : ((upper n)ᵀ *ᵥ dress n (bias d s) f) ⟨w+1,hi⟩ =
        1/2 * edge n w * (root n (bias d s) w * f w) := by
      unfold mulVec dotProduct
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · simp [upper,j,dress]
      · intro k _ hk
        have hx : k.val ≠ w := fun h => hk (Fin.ext h)
        simp [upper,hx]
    simp only [he,Nat.cast_succ,Nat.add_sub_cancel]
    linarith only [congrArg (fun z => z*f w) hu]

private theorem diagonal (n w : ℕ) (s : ℝ) :
    s*spikeCost n w = s*w+wall n s w := by
  unfold wall spikeCost
  split <;> ring

/-- Exact action on the full finite basis, including the endpoint
layers and the exceptional row of Eq. (32). -/
theorem transform (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    spikeField n d s *ᵥ dress n (bias d s) f =
      dress n (bias d s) (operator n d s f) := by
  funext i
  rw [spikeField,unitDriver,spin_split,spikeHP,add_mulVec,smul_mulVec,smul_mulVec,
    smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,add_mulVec]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal]
  let v := dress n (bias d s) f
  let a := root n (bias d s) i.val
  have hx : v i = a*f i.val := rfl
  have hu := upper_row hd hs f i
  have hl := lower_row hd hs f i
  have hh := congrArg (fun z => z*(i.val:ℝ)*a*f i.val) (drift hd hs)
  have hc := congrArg (fun z => z*(a*f i.val)) (diagonal n i.val s)
  change (1-s)*(d*((n:ℝ)/2*v i-((upper n *ᵥ v) i+((upper n)ᵀ *ᵥ v) i)))+
    s*(spikeCost n i.val*v i) = a*operator n d s f i.val
  rw [hx,operator,offset,generator]
  unfold a v at *
  linarith only [hu,hl,hh,hc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
