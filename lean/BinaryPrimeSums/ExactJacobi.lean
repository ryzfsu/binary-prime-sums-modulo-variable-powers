/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.Statements

@[expose] public section

open scoped BigOperators
open Polynomial

namespace BinaryPrimeSums
noncomputable section

/-- A count-valued convolution yields the signed Jacobi criterion after inversion. -/
theorem exact_jacobi_sign {E I : Type*} [Field E] [Fintype E] [Fintype I]
    (χ : I → E → ℂ) (hχ : ∀ i x y, χ i (x*y) = χ i x * χ i y)
    (a b : I → ℂ) (A B : E → ℂ) (H scale : ℝ)
    (hA : ∀ x, (H : ℂ) * A x = ∑ i : I, a i * χ i x)
    (hB : ∀ x, (H : ℂ) * B x = ∑ i : I, b i * χ i x)
    (f : E) (hf : f ≠ 0) (r : ℕ) (hH : 0 < H) (hs : 0 < scale)
    (hr : (∑ x : E, A x * B (f-x)) = (scale : ℂ) * (r : ℂ)) (principal : I) :
    let T := fun i j => (a i * b j * (χ i f * χ j f)) *
      ∑ u : E, χ i u * χ j (1-u)
    let main := (T principal principal).re
    let residual := (∑ i : I, ∑ j : I, T i j).re - main
    H^2 * scale * (r : ℝ) = main + residual ∧
      (0 < r ↔ 0 < main + residual) := by
  dsimp
  have h := fourier_convolution χ hχ a b A B (H : ℂ) hA hB f hf
  rw [hr] at h
  have hre : H^2 * scale * (r : ℝ) =
      (∑ i : I, ∑ j : I, (a i * b j * (χ i f * χ j f)) *
        ∑ u : E, χ i u * χ j (1-u)).re := by
    have hl : ((H : ℂ)^2 * ((scale : ℂ) * (r : ℂ))) =
        ((H^2 * scale * (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hl] at h
    exact congrArg Complex.re h
  simp only [add_comm _ (_ - _), sub_add_cancel]
  exact ⟨hre, by
    rw [← hre, mul_pos_iff_of_pos_left (mul_pos (pow_pos hH _) hs)]
    exact_mod_cast Iff.rfl⟩

/-- Push a weight function on a finite set to the additive field. -/
def pushedWeight {P E : Type*} [DecidableEq E]
    (s : Finset P) (r : P → E) (w : P → ℂ) (x : E) : ℂ :=
  ∑ p ∈ s, if r p = x then w p else 0

/-- Pairing two pushed weights counts precisely the pairs with the prescribed sum. -/
theorem pushed_convolution {P E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (s t : Finset P) (r : P → E) (w v : P → ℂ) (f : E) :
    (∑ x : E, pushedWeight s r w x * pushedWeight t r v (f-x)) =
      ∑ p ∈ s, w p * ∑ q ∈ t, if r q = f - r p then v q else 0 := by
  classical
  unfold pushedWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (r p)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- A pushed Fourier coefficient is the corresponding weighted character sum. -/
theorem pushed_transform {P E : Type*} [Fintype E] [DecidableEq E]
    (s : Finset P) (r : P → E) (w : P → ℂ) (χ : E → ℂ) :
    (∑ x : E, pushedWeight s r w x * star (χ x)) =
      ∑ p ∈ s, w p * star (χ (r p)) := by
  classical
  unfold pushedWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (r p)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

end
end BinaryPrimeSums

#print axioms BinaryPrimeSums.exact_jacobi_sign
#print axioms BinaryPrimeSums.pushed_convolution
#print axioms BinaryPrimeSums.pushed_transform
