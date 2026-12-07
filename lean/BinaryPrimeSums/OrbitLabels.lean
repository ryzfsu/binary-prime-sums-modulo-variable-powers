/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangMoment
public import BinaryPrimeSums.TwistDictionary
public import BinaryPrimeSums.SplitFrobenius

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

theorem residue_unit_of_eval_zero_ne (k : ℕ) (P : K[X]) (h : P.eval 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ k}) P) := by
  let f := AdjoinRoot.mk ((X : K[X]) ^ k)
  have hX : ¬ (X : K[X]) ∣ P := by
    intro hdiv
    apply h
    obtain ⟨Q, rfl⟩ := hdiv
    simp
  have hcop : IsCoprime (X : K[X]) P := (irreducible_X.isCoprime_or_dvd P).resolve_right hX
  obtain ⟨a, b, hab⟩ := hcop.symm.pow_right (n := k)
  have hzero : f ((X : K[X]) ^ k) = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have hmul : f P * f a = 1 := by
    simpa [map_add, map_mul, hzero, mul_comm] using congrArg f hab
  exact isUnit_iff_exists_inv.mpr ⟨f a, hmul⟩

theorem normLinear_eval_zero_ne (y : L) (hy : y ≠ 0) :
    (ArithmeticEuler.normLinear (K := K) y).eval 0 ≠ 0 := by
  intro h
  have he := congrArg (fun P : L[X] => P.eval 0)
    (ArithmeticEuler.map_normLinear_eq_frobenius_prod (K := K) y)
  have hm : ((ArithmeticEuler.normLinear (K := K) y).map (algebraMap K L)).eval 0 =
      algebraMap K L ((ArithmeticEuler.normLinear (K := K) y).eval 0) := by
    exact Polynomial.eval_zero_map _ _
  rw [hm] at he
  simp only [map_zero, h, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => neg_ne_zero.mpr (pow_ne_zero _ hy))) he.symm

noncomputable def orbitResidueUnit (k : ℕ) (y : Lˣ) : (Residue K ((X : K[X]) ^ k))ˣ :=
  (residue_unit_of_eval_zero_ne k _ (normLinear_eval_zero_ne y.val y.ne_zero)).unit

theorem char_normLinear_at_unit (k : ℕ) (χ : DirichletChar K ((X : K[X]) ^ k)) (y : Lˣ) :
    hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y.val) =
      χ (Additive.ofMul (orbitResidueUnit k y)) := by
  classical
  unfold hayesValue orbitResidueUnit
  dsimp only
  rw [dite_eq_left (residue_unit_of_eval_zero_ne k _ (normLinear_eval_zero_ne y.val y.ne_zero))]
  rfl

theorem char_normLinear_at_zero {k : ℕ} (hk : 0 < k)
    (χ : DirichletChar K ((X : K[X]) ^ k)) :
    hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) (0 : L)) = 0 := by
  classical
  let R := Residue K ((X : K[X]) ^ k)
  let ev : R →+* K :=
    Ideal.Quotient.lift _ (evalRingHom 0) (by
      intro P hP
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      simp [zero_pow (Nat.ne_of_gt hk)])
  have hz : ev (Ideal.Quotient.mk (Ideal.span {((X : K[X]) ^ k)}) 
      (ArithmeticEuler.normLinear (K := K) (0 : L))) = 0 := by
    change (ArithmeticEuler.normLinear (K := K) (0 : L)).eval 0 = 0
    have he := congrArg (fun P : L[X] => P.eval 0)
      (ArithmeticEuler.map_normLinear_eq_frobenius_prod (K := K) (0 : L))
    have hm : ((ArithmeticEuler.normLinear (K := K) (0 : L)).map (algebraMap K L)).eval 0 =
        algebraMap K L ((ArithmeticEuler.normLinear (K := K) (0 : L)).eval 0) := by
      exact Polynomial.eval_zero_map _ _
    rw [hm] at he
    let i₀ : Fin (Module.finrank K L) := ⟨0, Module.finrank_pos⟩
    have hr : i₀ ∈ Finset.univ := Finset.mem_univ _
    have hprod : (∏ i : Fin (Module.finrank K L), ((X : L[X]) -
        C ((0 : L) ^ (Fintype.card K ^ (i : ℕ)))).eval 0) = 0 := by
      apply Finset.prod_eq_zero hr
      simp [zero_pow (Nat.ne_of_gt (pow_pos Fintype.card_pos _))]
    rw [Polynomial.eval_prod] at he
    apply (algebraMap K L).injective
    simpa only [map_zero, hprod] using he
  unfold hayesValue
  dsimp only
  rw [dite_eq_right]
  intro h
  have hh := h.map ev
  rw [hz] at hh
  exact not_isUnit_zero hh

#print axioms normLinear_eval_zero_ne
#print axioms char_normLinear_at_unit
#print axioms char_normLinear_at_zero

end BinaryPrimeSums.LangTorsor
