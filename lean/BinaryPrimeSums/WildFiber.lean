/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.SplitFrobenius
public import BinaryPrimeSums.PrincipalTransfer

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

/-- Polynomial whose first coefficients are the wild coordinates of a fibre point. -/
noncomputable def pointWildPolynomial (m : ℕ) (w : ℕ → E) : E[X] :=
  ∑ t ∈ Finset.range (m + 1), monomial t (w t)

theorem pointWildPolynomial_coeff (m : ℕ) (w : ℕ → E) {t : ℕ} (ht : t ≤ m) :
    (pointWildPolynomial m w).coeff t = w t := by
  classical
  simp [pointWildPolynomial, coeff_sum, coeff_monomial, Finset.mem_range, Nat.lt_succ_iff, ht]

theorem pointWildPolynomial_lang (m : ℕ) (u : E) (w : ℕ → E) (hw0 : w 0 = 1)
    (hw : ∀ t < m, w (t + 1) ^ Fintype.card K - w (t + 1) = -u * w t) :
    truncatedFrobenius K E (m + 1)
        (AdjoinRoot.mk (X ^ (m + 1)) (pointWildPolynomial m w)) =
      AdjoinRoot.mk (X ^ (m + 1)) (1 - C u * X) *
        AdjoinRoot.mk (X ^ (m + 1)) (pointWildPolynomial m w) := by
  let W := pointWildPolynomial m w
  let φ := (FiniteField.frobeniusAlgHom K E).toRingHom
  let π := AdjoinRoot.mk ((X : E[X]) ^ (m + 1))
  have hmap : (truncatedFrobenius K E (m + 1)).comp π =
      π.comp (Polynomial.mapRingHom φ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [π, φ, truncatedFrobenius, AdjoinRoot.mk_C, RingHom.comp_apply]
    · simp [π, φ, truncatedFrobenius, AdjoinRoot.mk_X, RingHom.comp_apply]
  change truncatedFrobenius K E (m + 1) (π W) = π (1 - C u * X) * π W
  have hW := DFunLike.congr_fun hmap W
  change truncatedFrobenius K E (m + 1) (π W) = π (W.map φ) at hW
  rw [hW, ← map_mul]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply AdjoinRoot.mk_eq_zero.mpr
  apply X_pow_dvd_iff.mpr
  intro n hn
  have hnm : n ≤ m := by omega
  simp only [coeff_sub, coeff_map, sub_mul, one_mul]
  rw [pointWildPolynomial_coeff _ _ hnm]
  have hφ (a : E) : φ a = a ^ Fintype.card K :=
    FiniteField.frobeniusAlgHom_apply K E a
  rw [hφ]
  cases n with
  | zero =>
    have hzero : ((C u * X) * W).coeff 0 = 0 := by simp [mul_assoc, ← mul_comm X W, coeff_C_mul]
    rw [hzero, hw0]
    simp
  | succ n =>
    have hcoeff : ((C u * X) * W).coeff (n + 1) = u * w n := by
      rw [mul_assoc, mul_comm X W, coeff_C_mul, coeff_mul_X,
        pointWildPolynomial_coeff _ _ (by omega)]
    rw [hcoeff]
    have hr := hw n (by omega)
    linear_combination hr

#print axioms pointWildPolynomial_coeff
#print axioms pointWildPolynomial_lang

end BinaryPrimeSums.LangTorsor
