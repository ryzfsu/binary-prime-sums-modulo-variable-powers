/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangFrobenius
public import BinaryPrimeSums.LangTruncated

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

/-- The tame and principal-unit multipliers give the orbit polynomial
after inverting the tame scalar. The equality holds before truncation. -/
theorem orbit_polynomial_of_tame_inverse {E : Type*} [Field E]
    (q r : ℕ) (u : E) (hu : u ≠ 0) :
    (∏ i ∈ Finset.range r, (X - C ((u⁻¹) ^ (q ^ i)) : E[X])) =
      C (∏ i ∈ Finset.range r, -u ^ (q ^ i))⁻¹ *
        ∏ i ∈ Finset.range r, (1 - C (u ^ (q ^ i)) * X) := by
  rw [← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let t := u ^ (q ^ i)
  have ht : t ≠ 0 := pow_ne_zero _ hu
  rw [inv_pow]
  change X - C t⁻¹ = C (-t)⁻¹ * (1 - C t * X)
  have hcancel : C (-t)⁻¹ * (C t : E[X]) = -1 := by
    rw [← map_mul]
    simp [ht]
  rw [mul_sub, mul_one, ← mul_assoc, hcancel, inv_neg, map_neg]
  ring

/-- A split Lang equation can be iterated on its tame multiplier separately. -/
theorem tame_frobenius_product {K F : Type*} [Field K] [Fintype K]
    [Field F] [Algebra K F] (u eta : F)
    (h : eta ^ Fintype.card K = -u * eta) (r : ℕ) :
    eta ^ (Fintype.card K ^ r) =
      (∏ i ∈ Finset.range r, -(u ^ (Fintype.card K ^ i))) * eta := by
  let q := Fintype.card K
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : eta ^ (q ^ (r + 1)) = (eta ^ q) ^ (q ^ r) := by
      rw [← pow_mul, pow_succ']
    change eta ^ (q ^ (r + 1)) = _
    rw [hs, show eta ^ q = -u * eta from h, mul_pow, ih, Finset.prod_range_succ]
    have hn : (-u) ^ (q ^ r) = -(u ^ (q ^ r)) := by
      have hneg (x : F) : (-x) ^ q = -(x ^ q) :=
        map_neg (FiniteField.frobeniusAlgHom K F) x
      clear h hs ih
      induction r with
      | zero => simp
      | succ r hr => rw [pow_succ, pow_mul, pow_mul, hr, hneg]
    rw [hn]
    ac_rfl

/-- Wild Frobenius iteration in the truncated coordinate. -/
theorem principal_frobenius_product
    (K F : Type*) [Field K] [Fintype K] [Field F] [Algebra K F]
    (k r : ℕ) (u : F) (W : AdjoinRoot ((X : F[X]) ^ k))
    (h : truncatedFrobenius K F k W = AdjoinRoot.mk (X ^ k) (1 - C u * X) * W) :
    frobeniusOrbit (truncatedFrobenius K F k) W r =
      AdjoinRoot.mk (X ^ k)
        (∏ i ∈ Finset.range r, (1 - C (u ^ (Fintype.card K ^ i)) * X)) * W := by
  let phi := truncatedFrobenius K F k
  let pi := AdjoinRoot.mk ((X : F[X]) ^ k)
  have hX : phi (pi X) = pi X := by simp [phi, pi, truncatedFrobenius, AdjoinRoot.mk_X]
  have hC (a : F) : phi (pi (C a)) = pi (C (a ^ Fintype.card K)) := by
    simp only [phi, pi, truncatedFrobenius, AdjoinRoot.mk_C]
    rw [AdjoinRoot.map_of]
    rfl
  have hprod (i : ℕ) : frobeniusOrbit phi (pi (1 - C u * X)) i =
      pi (1 - C (u ^ (Fintype.card K ^ i)) * X) := by
    induction i with
    | zero => simp [frobeniusOrbit]
    | succ i ih =>
      rw [frobeniusOrbit, ih]
      simp only [map_sub, map_mul, map_one, hC, hX, pow_succ (Fintype.card K) i, pow_mul]
  calc
    frobeniusOrbit phi W r =
        (∏ i ∈ Finset.range r, frobeniusOrbit phi (pi (1 - C u * X)) i) * W :=
      frobeniusOrbit_of_lang phi _ W h r
    _ = (∏ i ∈ Finset.range r, pi (1 - C (u ^ (Fintype.card K ^ i)) * X)) * W := by
      congr 1
      exact Finset.prod_congr rfl (fun i _ => hprod i)
    _ = pi (∏ i ∈ Finset.range r, (1 - C (u ^ (Fintype.card K ^ i)) * X)) * W := by
      rw [map_prod]

/-- Equality on the generators extends to every algebraic expression that
admits an expression as a linear combination of the given monomials. -/
theorem twist_eval_of_monomial_span
    {K A F : Type*} [CommRing K] [CommRing A] [CommRing F] [Algebra K A]
    (P : A →+* F) (twist : A →+* A) (phi : F →+* F) {ι : Type*}
    (monomial : ι → A) (s : Finset ι) (c : ι → K) (g : A)
    (hg : g = ∑ i ∈ s, algebraMap K A (c i) * monomial i)
    (hscalar : ∀ a : K, phi (P (algebraMap K A a)) = P (twist (algebraMap K A a)))
    (hmonomial : ∀ i ∈ s, phi (P (monomial i)) = P (twist (monomial i))) :
    phi (P g) = P (twist g) := by
  rw [hg]
  simp only [map_sum, map_mul, hscalar]
  exact Finset.sum_congr rfl (fun i hi => by rw [hmonomial i hi])

#print axioms orbit_polynomial_of_tame_inverse
#print axioms tame_frobenius_product
#print axioms principal_frobenius_product
#print axioms twist_eval_of_monomial_span

end BinaryPrimeSums.LangTorsor
