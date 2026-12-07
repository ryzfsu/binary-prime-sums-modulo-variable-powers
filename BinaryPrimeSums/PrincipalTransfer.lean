/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.PrincipalCoefficients

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

/-- Read the wild coordinate identity from the product in the truncated quotient. -/
theorem principal_coords_of_mk_product {K E : Type*} [Field K] [Field E] [Algebra K E]
    (k Q : ℕ) (a : K[X]) (W : E[X]) (w : ℕ → E)
    (hw : ∀ t < k, W.coeff t = w t)
    (φ : E →+* E) (hφ : ∀ x : E, φ x = x ^ Q)
    (h : AdjoinRoot.mk ((X : E[X]) ^ k) (W.map φ) =
      AdjoinRoot.mk ((X : E[X]) ^ k) (a.map (algebraMap K E) * W))
    (t : ℕ) (ht : t < k) :
    w t ^ Q = ∑ j ∈ Finset.range (t + 1), algebraMap K E (a.coeff j) * w (t - j) := by
  have hdiv : (X : E[X]) ^ k ∣ W.map φ - a.map (algebraMap K E) * W := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, h, sub_self]
  have hc := coeff_eq_of_X_pow_dvd_sub ht hdiv
  rw [coeff_map, hw t ht, hφ, coeff_mul_eq_triangular] at hc
  rw [hc]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_map, hw _ (lt_of_le_of_lt (Nat.sub_le _ _) ht)]

#print axioms principal_coords_of_mk_product

end BinaryPrimeSums.LangTorsor
