/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.OrbitLabels

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

variable {K L H : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

noncomputable def frobeniusLabel {k : ℕ}
    (labels : H ≃ Additive (Residue K ((X : K[X]) ^ k))ˣ) (u : Lˣ) : H :=
  labels.symm (Additive.ofMul (orbitResidueUnit k u⁻¹))

theorem sum_normLinear_eq_label_counts {k : ℕ} (hk : 0 < k) [Fintype H] [DecidableEq H]
    [Fintype Lˣ]
    (χ : DirichletChar K ((X : K[X]) ^ k))
    (labels : H ≃ Additive (Residue K ((X : K[X]) ^ k))ˣ) :
    (∑ y : L, hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)) =
      ∑ h : H, χ (labels h) *
        (((Finset.univ.filter (fun u : Lˣ => frobeniusLabel labels u = h)).card : ℕ) : ℂ) := by
  classical
  let weight (y : L) := hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)
  let e : Lˣ ≃ {y : L // y ≠ 0} :=
    { toFun := fun u => ⟨↑(u⁻¹), (u⁻¹).ne_zero⟩
      invFun := fun y => (Units.mk0 y.val y.property)⁻¹
      left_inv := fun u => by
        apply inv_injective
        simp only [inv_inv]
        apply Units.ext
        rfl
      right_inv := fun y => by simp }
  have hzero : weight 0 = 0 := char_normLinear_at_zero (L := L) hk χ
  have hrestrict : (∑ y : L, weight y) = ∑ y : {y : L // y ≠ 0}, weight y.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun y : L => y ≠ 0)) (by simp) weight]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = 0
    · subst y
      simp [hzero]
    · simp [hy]
  change (∑ y : L, weight y) = _
  rw [hrestrict]
  have hreindex : (∑ y : {y : L // y ≠ 0}, weight y.val) =
      ∑ u : Lˣ, χ (labels (frobeniusLabel labels u)) := by
    symm
    refine Fintype.sum_equiv e _ _ fun u => ?_
    simp only [frobeniusLabel, Equiv.apply_symm_apply]
    exact (char_normLinear_at_unit k χ u⁻¹).symm
  rw [hreindex, sum_twisted_fiber_counts (frobeniusLabel labels) (fun h => χ (labels h))]
  exact Finset.sum_congr rfl fun h _ => mul_comm _ _

#print axioms sum_normLinear_eq_label_counts

end BinaryPrimeSums.LangTorsor
