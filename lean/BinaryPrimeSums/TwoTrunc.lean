/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.RootsExist

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The extension by zero of a nonprincipal character sums to zero,
including when the residue ring has nonzero nonunits. -/
private theorem sum_atResidue_eq_zero {M : Poly K} [Fintype (Residue K M)]
    (χ : DirichletChar K M) (hχ : χ ≠ 1) :
    (∑ x : Residue K M, atResidue K χ x) = 0 := by
  classical
  letI : Fintype (Additive (Residue K M)ˣ) := Fintype.ofFinite _
  have hs : (∑ u : Additive (Residue K M)ˣ, χ u) =
      ∑ x ∈ (Finset.univ : Finset (Residue K M)).filter IsUnit, atResidue K χ x := by
    apply Finset.sum_bij (fun u _ => (u.toMul : Residue K M))
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.toMul.isUnit⟩
    · intro u _ v _ he
      exact congrArg Additive.ofMul (Units.ext he)
    · intro x hx
      obtain ⟨_, hu⟩ := Finset.mem_filter.mp hx
      exact ⟨Additive.ofMul hu.unit, Finset.mem_univ _, hu.unit_spec⟩
    · intro u _
      have hu : IsUnit (u.toMul : Residue K M) := u.toMul.isUnit
      have he : hu.unit = u.toMul := Units.ext hu.unit_spec
      simp only [atResidue, dite_eq_left hu, he]
      rfl
  rw [← AddChar.sum_eq_zero_of_ne_one hχ, hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : IsUnit x <;> simp [atResidue, hx]

/-- Nonprincipal ordinary Dirichlet coefficients vanish at and above the
modulus degree for every nonconstant monic modulus. -/
theorem ordinary_lcoeff_eq_zero {M : Poly K} (hM : M.Monic) (hM1 : M ≠ 1)
    (χ : DirichletChar K M) (hχ : χ ≠ 1) (n : ℕ) (hn : M.natDegree ≤ n) :
    dirichletLCoeff K (toHayes K χ) n = 0 := by
  classical
  letI : Fintype (AdjoinRoot M) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hM).equivFun.toEquiv.symm
  let f : AdjoinRoot M → ℂ := atResidue K χ
  change (∑ A ∈ monics K n, f (AdjoinRoot.mk M A)) = 0
  rw [monics_sum_by_residue M hM hM1 n hn f]
  letI : Fintype (Residue K M) := inferInstanceAs (Fintype (AdjoinRoot M))
  have hs : (∑ x : AdjoinRoot M, f x) = 0 := sum_atResidue_eq_zero χ hχ
  simp [hs]

theorem ternaryTwo_inverse_roots
    (χ : DirichletChar (ZMod 3) ((X : Poly (ZMod 3)) ^ 2))
    (hχ : χ ≠ 1) (j : ℕ) :
    (inverseRootPolynomial [-(dirichletLCoeff (ZMod 3) (toHayes (ZMod 3) χ) 1)]).coeff j =
      dirichletLCoeff (ZMod 3) (toHayes (ZMod 3) χ) j := by
  let a := dirichletLCoeff (ZMod 3) (toHayes (ZMod 3) χ)
  change ((1 - C (-a 1) * X) * 1 : Polynomial ℂ).coeff j = a j
  rw [mul_one, coeff_sub, coeff_C_mul_X]
  rcases j with _ | j
  · simp only [coeff_one_zero, ite_eq_right (show (0 : ℕ) ≠ 1 by decide), sub_zero]
    change 1 = ArithmeticEuler.monicCoeff (hayesValue (ZMod 3) (toHayes (ZMod 3) χ)) 0
    have h := ArithmeticEuler.monicSeries_const (hayesValue (ZMod 3) (toHayes (ZMod 3) χ))
    change ArithmeticEuler.monicCoeff (hayesValue (ZMod 3) (toHayes (ZMod 3) χ)) 0 = _ at h
    rw [h]
    simp [hayesValue, toHayes]
  · rcases j with _ | j
    · simp [Polynomial.coeff_one]
    · have hM : ((X : Poly (ZMod 3)) ^ 2).Monic := monic_X_pow _
      have hdeg : (((X : Poly (ZMod 3)) ^ 2).natDegree) = 2 := natDegree_X_pow _
      have hM1 : (X : Poly (ZMod 3)) ^ 2 ≠ 1 := by
        intro h
        rw [h, natDegree_one] at hdeg
        omega
      rw [show a (j + 1 + 1) = 0 from ordinary_lcoeff_eq_zero hM hM1 χ hχ _
        (by rw [hdeg]; omega)]
      simp [Polynomial.coeff_one]

end
end BinaryPrimeSums

#print axioms BinaryPrimeSums.ordinary_lcoeff_eq_zero
#print axioms BinaryPrimeSums.ternaryTwo_inverse_roots
