/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ExactJacobi
public import BinaryPrimeSums.Core.PrimeBridge

@[expose] public section

open scoped BigOperators
open Polynomial

namespace BinaryPrimeSums
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

private theorem coeff_monic_model (n : ℕ) (a : Fin n → K) (i : ℕ) :
    (X ^ n + ∑ j : Fin n, monomial j (a j) : K[X]).coeff i =
      if hi : i < n then a ⟨i, hi⟩ else if i = n then 1 else 0 := by
  classical
  rw [coeff_add, finsetSum_coeff, coeff_X_pow]
  by_cases hi : i < n
  · have hn : i ≠ n := ne_of_lt hi
    rw [dite_eq_left hi, ite_eq_right hn, zero_add]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp
    · intro j _ hj
      have hne : j.val ≠ i := fun h => hj (Fin.ext h)
      simp [coeff_monomial, hne, Ne.symm hne]
    · simp
  · rw [dite_eq_right hi]
    have hzero : (∑ j : Fin n, (monomial j (a j)).coeff i) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val ≠ i := fun h => hi (h ▸ j.isLt)
      simp [coeff_monomial, hne, Ne.symm hne]
    rw [hzero, add_zero]

theorem mem_monics_iff (n : ℕ) (P : Poly K) :
    P ∈ monics K n ↔ P.Monic ∧ P.natDegree = n := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    have hn : (X ^ n + ∑ j : Fin n, monomial j (a j) : K[X]).coeff n = 1 := by
      rw [coeff_monic_model]; simp
    have hle : (X ^ n + ∑ j : Fin n, monomial j (a j) : K[X]).natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff_monic_model]; simp [not_lt_of_ge hi.le, ne_of_gt hi]
    have heq := le_antisymm hle (le_natDegree_of_ne_zero (show _ ≠ 0 by rw [hn]; exact one_ne_zero))
    exact ⟨by rwa [Monic, ← coeff_natDegree, heq], heq⟩
  · rintro ⟨hm, hd⟩
    apply Finset.mem_image.mpr
    refine ⟨fun j => P.coeff j, Finset.mem_univ _, ?_⟩
    ext i
    rw [coeff_monic_model]
    by_cases hlt : i < n
    · simp [hlt]
    · rw [dite_eq_right hlt]
      by_cases h : i = n
      · subst i
        rw [ite_eq_left rfl, ← hd, coeff_natDegree]
        exact hm.symm
      · rw [ite_eq_right h, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem reflected_monic {n : ℕ} (F P : Poly K) (hF : F.Monic)
    (hn : F.natDegree = n) (hp : P.natDegree < n) :
    F - P ∈ monics K n := by
  apply (mem_monics_iff K n _).mpr
  have hd : P.degree < F.degree := by
    rw [degree_eq_natDegree hF.ne_zero]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (hn ▸ hp))
  exact ⟨(leadingCoeff_sub_of_degree_lt hd).trans hF,
    (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans hn⟩

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- Injectivity up through the target degree identifies the residue convolution
with the exact polynomial representation count. -/
theorem polynomial_convolution (r : Poly K →+* E) {n : ℕ} (hn : 2 ≤ n)
    (F : Poly K) (hF : F.Monic) (hd : F.natDegree = n)
    (hinj : ∀ U V : Poly K, U.natDegree ≤ n → V.natDegree ≤ n → r U = r V → U = V) :
    let A := pushedWeight (monics K (n-1)) r (fun P => (irrWeight K (n-1) P : ℂ))
    let B := pushedWeight (monics K n) r (fun Q => (irrWeight K n Q : ℂ))
    (∑ x : E, A x * B (r F-x)) = (((n-1 : ℕ) : ℂ) * (n : ℂ)) * reprCount K n F := by
  classical
  dsimp
  rw [pushed_convolution]
  have hweighted := congrArg (fun a : ℕ => (a : ℂ)) (reflected_weighted_count K n F)
  push_cast at hweighted
  rw [← hweighted]
  apply Finset.sum_congr rfl
  intro P hp
  congr 1
  have hpdeg := ((mem_monics_iff K _ _).mp hp).2
  have hm := reflected_monic K F P hF hd (by omega)
  have hmdeg := ((mem_monics_iff K _ _).mp hm).2
  rw [Finset.sum_eq_single (F-P)]
  · simp
  · intro Q hQ hne
    have hqdeg := ((mem_monics_iff K _ _).mp hQ).2
    apply ite_eq_right
    intro h
    apply hne
    apply hinj Q (F-P) (by omega) (by omega)
    simpa using h
  · exact fun h => (h hm).elim

end
end BinaryPrimeSums

#print axioms BinaryPrimeSums.polynomial_convolution
