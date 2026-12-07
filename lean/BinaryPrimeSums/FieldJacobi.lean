/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.PolynomialJacobi

@[expose] public section

open scoped BigOperators
open Polynomial

namespace BinaryPrimeSums
noncomputable section

variable {E : Type*} [Field E] [Fintype E] [Fintype (Additive Eˣ)]

abbrev FieldChar (E : Type*) [Field E] := AddChar (Additive Eˣ) ℂ

def zeroExtended (χ : FieldChar E) (x : E) : ℂ := by
  classical
  exact
    if h : x ≠ 0 then χ (Additive.ofMul (Units.mk0 x h)) else 0

theorem zeroExtended_mul (χ : FieldChar E) (x y : E) :
    zeroExtended χ (x*y) = zeroExtended χ x * zeroExtended χ y := by
  classical
  by_cases hx : x = 0
  · simp [hx, zeroExtended]
  by_cases hy : y = 0
  · simp [hy, zeroExtended]
  simp only [zeroExtended, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy)]
  have he : Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := by
    ext
    rfl
  rw [he]
  exact χ.map_add_eq_mul _ _

theorem unit_dual_sum [DecidableEq E] {x : E} (hx : x ≠ 0) (y : E) :
    (∑ χ : FieldChar E, star (zeroExtended χ y) * zeroExtended χ x) =
      if x = y then (Fintype.card (Additive Eˣ) : ℂ) else 0 := by
  classical
  by_cases hy : y = 0
  · simp [zeroExtended, hy, hx]
  let u : Additive Eˣ := Additive.ofMul (Units.mk0 x hx)
  let v : Additive Eˣ := Additive.ofMul (Units.mk0 y hy)
  have huv : u = v ↔ x = y := by
    constructor
    · intro h
      exact congrArg (fun a : Additive Eˣ => (a.toMul : E)) h
    · intro h
      subst y
      rfl
  have hterm (χ : FieldChar E) :
      star (zeroExtended χ y) * zeroExtended χ x = χ (u-v) := by
    have hp : (χ v) ^ addOrderOf v = 1 := by
      rw [← χ.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, χ.map_zero_eq_one]
    have hstar : star (χ v) = (χ v)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hp (addOrderOf_pos v).ne')).symm
    simp only [zeroExtended, dite_eq_left hx, dite_eq_left hy]
    change star (χ v) * χ u = χ (u-v)
    rw [hstar, χ.map_sub_eq_div, div_eq_mul_inv, mul_comm]
  simp only [hterm]
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, huv]

/-- Fourier inversion for a weight supported on the nonzero elements of a field. -/
theorem field_inversion (A : E → ℂ) (hA : A 0 = 0) (x : E) :
    (Fintype.card (Additive Eˣ) : ℂ) * A x =
      ∑ χ : FieldChar E, (∑ y : E, A y * star (zeroExtended χ y)) * zeroExtended χ x := by
  classical
  by_cases hx : x = 0
  · simp [hx, hA, zeroExtended]
  symm
  calc
    _ = ∑ χ : FieldChar E, ∑ y : E, A y * (star (zeroExtended χ y) * zeroExtended χ x) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = ∑ y : E, A y * ∑ χ : FieldChar E, star (zeroExtended χ y) * zeroExtended χ x := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [unit_dual_sum hx, mul_ite, mul_zero]
      simp [Finset.sum_ite_eq, mul_comm]

variable (K : Type*) [Field K] [Fintype K]

def primeFourier (r : Poly K →+* E) (j : ℕ) (χ : FieldChar E) : ℂ :=
  ∑ P ∈ monics K j, (irrWeight K j P : ℂ) * star (zeroExtended χ (r P))

def jacobiTerm (r : Poly K →+* E) (n : ℕ) (F : Poly K) (χ ψ : FieldChar E) : ℂ :=
  (primeFourier K r (n-1) χ * primeFourier K r n ψ *
    (zeroExtended χ (r F) * zeroExtended ψ (r F))) *
      ∑ u : E, zeroExtended χ u * zeroExtended ψ (1-u)

/-- The exact Jacobi identity for polynomial primes, with the positive sign
equivalent to the existence of a representation. -/
theorem polynomial_jacobi (r : Poly K →+* E) {n : ℕ} (hn : 2 ≤ n)
    (F : Poly K) (hF : F.Monic) (hd : F.natDegree = n)
    (hinj : ∀ U V : Poly K, U.natDegree ≤ n → V.natDegree ≤ n → r U = r V → U = V) :
    let H : ℝ := Fintype.card (Additive Eˣ)
    let main := (jacobiTerm K r n F 1 1).re
    let residual := (∑ χ : FieldChar E, ∑ ψ : FieldChar E, jacobiTerm K r n F χ ψ).re - main
    H^2 * (((n-1 : ℕ) : ℝ) * (n : ℝ)) * (reprCount K n F : ℝ) = main + residual ∧
      (0 < reprCount K n F ↔ 0 < main + residual) := by
  classical
  have r_ne_zero (P : Poly K) (hp : P.Monic) (hpd : P.natDegree ≤ n) : r P ≠ 0 := by
    intro h
    exact hp.ne_zero (hinj P 0 hpd (by simp) (by simpa using h))
  let W := fun j => pushedWeight (monics K j) r (fun P => (irrWeight K j P : ℂ))
  have hw (j : ℕ) (hj : j ≤ n) : W j 0 = 0 := by
    apply Finset.sum_eq_zero
    intro P hp
    obtain ⟨hm, he⟩ := (mem_monics_iff K j P).mp hp
    simp [r_ne_zero P hm (he ▸ hj)]
  have hi (j : ℕ) (hj : j ≤ n) (x : E) :
      (Fintype.card (Additive Eˣ) : ℂ) * W j x =
        ∑ χ : FieldChar E, primeFourier K r j χ * zeroExtended χ x := by
    rw [field_inversion (W j) (hw j hj)]
    apply Finset.sum_congr rfl
    intro χ _
    rw [primeFourier, show (∑ y : E, W j y * star (zeroExtended χ y)) =
      ∑ P ∈ monics K j, (irrWeight K j P : ℂ) * star (zeroExtended χ (r P)) from
        pushed_transform _ _ _ _]
  have hH : (0 : ℝ) < Fintype.card (Additive Eˣ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Additive Eˣ))
  have hs : (0 : ℝ) < (((n-1 : ℕ) : ℝ) * (n : ℝ)) := by
    exact mul_pos (by exact_mod_cast (show 0 < n-1 by omega))
      (by exact_mod_cast (show 0 < n by omega))
  simpa only [jacobiTerm, Complex.ofReal_natCast, Complex.ofReal_mul] using
    exact_jacobi_sign zeroExtended zeroExtended_mul (primeFourier K r (n-1)) (primeFourier K r n)
      (W (n-1)) (W n) _ _ (by simpa using hi (n-1) (by omega)) (by simpa using hi n le_rfl)
      (r F) (r_ne_zero F hF hd.le) (reprCount K n F) hH hs
      (by simpa using polynomial_convolution K r hn F hF hd hinj) 1

theorem adjoinRoot_injective_degree {M : Poly K} {n : ℕ} (hd : n < M.natDegree) :
    ∀ U V : Poly K, U.natDegree ≤ n → V.natDegree ≤ n →
      AdjoinRoot.mk M U = AdjoinRoot.mk M V → U = V := by
  intro U V hU hV h
  have hdiv : M ∣ U-V := AdjoinRoot.mk_eq_zero.mp (by simp [h])
  by_contra he
  have hn : (U-V).natDegree ≤ n := (natDegree_sub_le U V).trans (max_le hU hV)
  exact (not_le_of_gt (lt_of_le_of_lt hn hd))
    (natDegree_le_of_dvd hdiv (sub_ne_zero.mpr he))

/-- Exact Jacobi criterion in the field defined by an irreducible polynomial of
degree strictly larger than the target degree. -/
theorem adjoinRoot_jacobi (M : Poly K) [Fact (Irreducible M)]
    [Fintype (AdjoinRoot M)] [Fintype (Additive (AdjoinRoot M)ˣ)]
    {n : ℕ} (hn : 2 ≤ n) (hM : n < M.natDegree)
    (F : Poly K) (hF : F.Monic) (hd : F.natDegree = n) :
    let H : ℝ := Fintype.card (Additive (AdjoinRoot M)ˣ)
    let term := jacobiTerm K (AdjoinRoot.mk M) n F
    let main := (term 1 1).re
    let residual := (∑ χ : FieldChar (AdjoinRoot M), ∑ ψ : FieldChar (AdjoinRoot M), term χ ψ).re - main
    H^2 * (((n-1 : ℕ) : ℝ) * (n : ℝ)) * (reprCount K n F : ℝ) = main + residual ∧
      (0 < reprCount K n F ↔ 0 < main + residual) :=
  polynomial_jacobi K (AdjoinRoot.mk M) hn F hF hd (adjoinRoot_injective_degree K hM)

end
end BinaryPrimeSums

#print axioms BinaryPrimeSums.polynomial_jacobi
#print axioms BinaryPrimeSums.adjoinRoot_injective_degree

#print axioms BinaryPrimeSums.adjoinRoot_jacobi
