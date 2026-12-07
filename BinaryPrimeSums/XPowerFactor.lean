/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ConsumerXPower
public import BinaryPrimeSums.TwoTrunc

@[expose] public section

open Polynomial

namespace BinaryPrimeSums
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- D1: complete ordinary character sums vanish from the modulus degree on. -/
theorem xpower_lcoeff_eq_zero {k : ℕ} (hk : 0 < k)
    (χ : DirichletChar K (X ^ k)) (hχ : χ ≠ 1) (n : ℕ) (hn : k ≤ n) :
    dirichletLCoeff K (toHayes K χ) n = 0 := by
  have hM : ((X : Poly K) ^ k).Monic := monic_X_pow _
  have hdegree : ((X : Poly K) ^ k).natDegree = k := natDegree_X_pow _
  have hM1 : (X : Poly K) ^ k ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdegree
    omega
  exact ordinary_lcoeff_eq_zero hM hM1 χ hχ n (hdegree.symm ▸ hn)

/-- The unit modulus admits only the principal character. -/
theorem xpower_zero_char_eq_one
    (χ : DirichletChar K (X ^ (0 : ℕ))) : χ = 1 := by
  change DirichletChar K (1 : Poly K) at χ
  change χ = (1 : DirichletChar K (1 : Poly K))
  letI : Subsingleton (Residue K (1 : Poly K)) :=
    Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
  apply AddChar.ext
  intro a
  have ha : a = 0 := congrArg Additive.ofMul
    (Units.ext (Subsingleton.elim (a.toMul : Residue K (1 : Poly K)) 1) :
        a.toMul = 1)
  rw [ha]
  simp

/-- The normalized factorization, with multiplicities counted in the list length. -/
private theorem poly_inverse_roots (p : Polynomial ℂ) (h0 : p.coeff 0 = 1) :
    ∃ xs : List ℂ, xs.length = p.natDegree ∧ p = inverseRootPolynomial xs := by
  classical
  have hp : p ≠ 0 := fun h => by simp [h] at h0
  have hsplit : p.Splits := IsAlgClosed.splits p
  let rs := p.roots.toList
  have he : p = C p.leadingCoeff * (rs.map (fun x => X - C x)).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    have hcoerce : ((rs.map (fun x => X - C x) : List (Polynomial ℂ)) :
        Multiset (Polynomial ℂ)) = p.roots.map (fun x => X - C x) := by
      conv_rhs => rw [← Multiset.coe_toList p.roots]
      rfl
    rw [← hcoerce, Multiset.prod_coe]
  have hnz : ∀ r ∈ rs, r ≠ 0 := by
    intro r hr hz
    subst r
    have hh := (mem_roots hp).mp (by simpa [rs] using hr)
    simp [IsRoot, ← coeff_zero_eq_eval_zero, h0] at hh
  have hfac : ∀ r ∈ rs, X - C r = C (-r) * (1 - C (r⁻¹) * X) := by
    intro r hr
    have hh : (-r) * r⁻¹ = (-1 : ℂ) := by simp [hnz r hr]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hh]
    simp only [map_neg, map_one]
    ring
  refine ⟨rs.map Inv.inv, ?_, ?_⟩
  · simpa [rs] using hsplit.natDegree_eq_card_roots.symm
  let c := p.leadingCoeff * (rs.map (fun r => -r)).prod
  have hscaled : p = C c * inverseRootPolynomial (rs.map Inv.inv) := by
    rw [he]
    unfold c inverseRootPolynomial
    rw [List.map_map]
    have hmap := List.map_congr_left (l := rs) hfac
    rw [hmap, List.prod_map_mul, ← mul_assoc]
    congr 1
    rw [map_mul, map_list_prod, List.map_map]
    rfl
  have heval' (xs : List ℂ) : (inverseRootPolynomial xs).eval 0 = 1 := by
    induction xs with
    | nil => simp [inverseRootPolynomial]
    | cons a xs ih =>
      change eval 0 ((1 - C a * X) * inverseRootPolynomial xs) = 1
      simp [ih]
  have heval := heval' (rs.map Inv.inv)
  have hc := congrArg (eval 0) hscaled
  simp only [eval_mul, eval_C, heval, mul_one, ← coeff_zero_eq_eval_zero, h0] at hc
  simpa [← hc] using hscaled

/-- D2: factor the untwisted L-polynomial in the frozen coefficient convention. -/
theorem xpower_inverse_roots {k : ℕ} (hk : 0 < k)
    (χ : DirichletChar K (X ^ k)) (hχ : χ ≠ 1) :
    ∃ roots : List ℂ, roots.length ≤ k - 1 ∧
      ∀ n, (inverseRootPolynomial roots).coeff n = dirichletLCoeff K (toHayes K χ) n := by
  classical
  let a := dirichletLCoeff K (toHayes K χ)
  let p : Polynomial ℂ := ∑ i ∈ Finset.range k, monomial i (a i)
  have hp (j : ℕ) : p.coeff j = a j := by
    rw [show p = ∑ i ∈ Finset.range k, monomial i (a i) from rfl,
      finsetSum_coeff]
    by_cases hj : j < k
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [coeff_monomial, hi]
      · exact fun h => (h (Finset.mem_range.mpr hj)).elim
    · rw [show a j = 0 from xpower_lcoeff_eq_zero hk χ hχ j (Nat.le_of_not_lt hj)]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ j := fun he => hj (he ▸ Finset.mem_range.mp hi)
      simp [coeff_monomial, hne]
  have h0 : p.coeff 0 = 1 := by
    rw [hp]
    change ArithmeticEuler.monicCoeff (hayesValue K (toHayes K χ)) 0 = 1
    have h := ArithmeticEuler.monicSeries_const (hayesValue K (toHayes K χ))
    change ArithmeticEuler.monicCoeff (hayesValue K (toHayes K χ)) 0 = _ at h
    rw [h]
    simp [hayesValue, toHayes]
  have hpdeg : p.natDegree ≤ k - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hp]
    exact xpower_lcoeff_eq_zero hk χ hχ n (by omega)
  obtain ⟨rs, hlen, he⟩ := poly_inverse_roots p h0
  exact ⟨rs, hlen.le.trans hpdeg, fun n => he ▸ hp n⟩

/-- At modulus X the same factorization has precisely the empty root list. -/
theorem xpower_one_inverse_roots
    (χ : DirichletChar K (X ^ (1 : ℕ))) (hχ : χ ≠ 1) :
    ∀ n, (inverseRootPolynomial []).coeff n = dirichletLCoeff K (toHayes K χ) n := by
  obtain ⟨roots, hlen, hcoeff⟩ := xpower_inverse_roots (by decide : 0 < (1 : ℕ)) χ hχ
  have hzero : roots.length = 0 := by omega
  have hemp : roots = [] := List.length_eq_zero_iff.mp hzero
  simpa only [hemp] using hcoeff

#print axioms xpower_lcoeff_eq_zero
#print axioms xpower_zero_char_eq_one
#print axioms xpower_inverse_roots
#print axioms xpower_one_inverse_roots

end
end BinaryPrimeSums
