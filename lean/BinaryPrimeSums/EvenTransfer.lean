/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.EvenEventualRadius
public import BinaryPrimeSums.ConsumerXPower

@[expose] public section

open Polynomial

namespace BinaryPrimeSums

variable {K : Type*} [Field K] [Fintype K]

/-- Eventual bounds for the even prime-power moments furnish the frozen X-power premise. -/
theorem weilDirichletFqXPower_of_even_moments
    (hfactor : ∀ (k : ℕ) (χ : DirichletChar K (X ^ k)), χ ≠ 1 →
      ∃ roots : List ℂ, roots.length ≤ k - 1 ∧
        ∀ n, (inverseRootPolynomial roots).coeff n = dirichletLCoeff K (toHayes K χ) n)
    (hmoment : ∀ (k : ℕ) (χ : DirichletChar K (X ^ k)), χ ≠ 1 →
      ∃ (C : ℝ) (N : ℕ), ∀ r ≥ N, 0 < r →
        ‖ArithmeticEuler.primePowerCoeff (hayesValue K (toHayes K χ)) (2 * r)‖ ≤
          C * (Fintype.card K : ℝ) ^ r) :
    WeilDirichletFqXPower K := by
  intro k χ hχ
  obtain ⟨roots, hlen, hcoeff⟩ := hfactor k χ hχ
  obtain ⟨C, N, hm⟩ := hmoment k χ hχ
  refine ⟨roots, hlen, ?_, hcoeff⟩
  have hq : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  intro a ha
  apply norm_le_of_even_eventual_list_power_sum_bound roots (Real.sqrt_pos.2 hq)
    (C := C) (N := max N 1) _ ha
  intro r hr
  have hrN : N ≤ r := (le_max_left N 1).trans hr
  have hrpos : 0 < r := (le_max_right N 1).trans hr
  have heq := hayes_log_derivative (toHayes K χ) roots hcoeff (2 * r) (by omega)
  have hb := hm r hrN hrpos
  rw [heq, norm_neg] at hb
  rw [pow_mul (Real.sqrt (Fintype.card K)) 2 r, Real.sq_sqrt hq.le]
  exact hb

end BinaryPrimeSums

#print axioms BinaryPrimeSums.weilDirichletFqXPower_of_even_moments

