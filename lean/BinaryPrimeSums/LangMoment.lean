/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.HayesLogDerivative
public import BinaryPrimeSums.Orbit

@[expose] public section

open scoped BigOperators
open Polynomial

namespace BinaryPrimeSums

open ArithmeticEuler

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- The inverse-root moment equals the negative sum of the character
evaluated on the descended orbit polynomials. -/
theorem dirichlet_root_moment_eq_neg_sum_normLinear
    {M : Poly K} (χ : DirichletChar K M) (roots : List ℂ)
    (hcoeff : ∀ n, (inverseRootPolynomial roots).coeff n =
      dirichletLCoeff K (toHayes K χ) n) :
    (roots.map (fun α => α ^ Module.finrank K L)).sum =
      -(∑ y : L, hayesValue K (toHayes K χ) (normLinear (K := K) y)) := by
  have hsum := sum_normLinear (L := L) (hayesValue K (toHayes K χ))
    (fun _ _ hA hB => hayesValue_mul_monic (toHayes K χ) hA hB)
    (hayesValue_one (toHayes K χ))
  rw [hsum, hayes_log_derivative (toHayes K χ) roots hcoeff _ Module.finrank_pos,
    neg_neg]

/-- A polynomial with the Frobenius product as its scalar extension
can be used directly as the norm polynomial in the moment sum. -/
theorem dirichlet_root_moment_eq_neg_sum_orbit
    {M : Poly K} (χ : DirichletChar K M) (roots : List ℂ)
    (hcoeff : ∀ n, (inverseRootPolynomial roots).coeff n =
      dirichletLCoeff K (toHayes K χ) n)
    (A : L → Poly K)
    (hA : ∀ y, (A y).map (algebraMap K L) =
      ∏ i : Fin (Module.finrank K L), (X - C (y ^ (Fintype.card K ^ (i : ℕ))))) :
    (roots.map (fun α => α ^ Module.finrank K L)).sum =
      -(∑ y : L, hayesValue K (toHayes K χ) (A y)) := by
  have hEq (y : L) : A y = normLinear (K := K) y := by
    have hm := (hA y).trans (map_normLinear_eq_frobenius_prod (K := K) y).symm
    ext n
    apply (algebraMap K L).injective
    simpa only [Polynomial.coeff_map] using
      congrArg (fun P : Polynomial L => P.coeff n) hm
  simpa only [hEq] using
    (dirichlet_root_moment_eq_neg_sum_normLinear (L := L) χ roots hcoeff)

end BinaryPrimeSums

#print axioms BinaryPrimeSums.dirichlet_root_moment_eq_neg_sum_normLinear
#print axioms BinaryPrimeSums.dirichlet_root_moment_eq_neg_sum_orbit
