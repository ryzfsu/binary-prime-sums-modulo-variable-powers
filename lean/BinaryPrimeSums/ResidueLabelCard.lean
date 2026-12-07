/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangBombieriWeights
public import BinaryPrimeSums.OrbitLabels

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

noncomputable section
open Classical

/-- Evaluation at `0` descends to `Residue K (X ^ (m + 1))`. -/
def evalZeroResidue (K : Type*) [Field K] (m : ℕ) :
    Residue K ((X : K[X]) ^ (m + 1)) →+* K :=
  Ideal.Quotient.lift (Ideal.span {(X : K[X]) ^ (m + 1)}) (Polynomial.evalRingHom 0) (by
    intro P hP
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    simp [zero_pow (Nat.succ_ne_zero m)])

/-- Canonical degree `≤ m` polynomial representative of a residue unit modulo `X ^ (m + 1)`. -/
def unitRepPoly {K : Type*} [Field K] (m : ℕ) (v : Kˣ × (Fin m → K)) : K[X] :=
  C v.1.val + ∑ i : Fin m, C (v.2 i) * X ^ (i.val + 1)

theorem unitRepPoly_coeff_zero {K : Type*} [Field K] (m : ℕ) (v : Kˣ × (Fin m → K)) :
    (unitRepPoly m v).coeff 0 = v.1.val := by
  simp [unitRepPoly, Polynomial.coeff_X_pow]

theorem unitRepPoly_coeff_succ {K : Type*} [Field K] (m : ℕ) (v : Kˣ × (Fin m → K)) (i : Fin m) :
    (unitRepPoly m v).coeff (i.val + 1) = v.2 i := by
  have hC : (C v.1.val).coeff (i.val + 1) = 0 := by simp
  rw [unitRepPoly, coeff_add, hC, zero_add, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro j _ hji
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact fun h => absurd (Fin.ext h.symm) hji
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

theorem isUnit_mk_of_coeff_zero_ne {K : Type*} [Field K] (m : ℕ) (P : K[X])
    (h0 : P.coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) P) := by
  let f := Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)})
  have hX : ¬ (X : K[X]) ∣ P := by
    intro hdiv
    apply h0
    obtain ⟨Q, rfl⟩ := hdiv
    simp [coeff_zero_eq_eval_zero]
  have hcop : IsCoprime (X : K[X]) P := (irreducible_X.isCoprime_or_dvd P).resolve_right hX
  obtain ⟨a, b, hab⟩ := hcop.symm.pow_right (n := m + 1)
  have hzero : f ((X : K[X]) ^ (m + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hmul : f P * f a = 1 := by
    simpa [map_add, map_mul, hzero, mul_comm] using congrArg f hab
  exact isUnit_iff_exists_inv.mpr ⟨f a, hmul⟩

theorem residue_rep_coeff_zero_ne {K : Type*} [Field K] (m : ℕ)
    (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) (P : K[X])
    (hP : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) P = h.val) :
    P.coeff 0 ≠ 0 := by
  have hu : IsUnit (evalZeroResidue K m h.val) := h.isUnit.map (evalZeroResidue K m)
  rw [← hP] at hu
  change IsUnit (P.eval 0) at hu
  rw [← coeff_zero_eq_eval_zero] at hu
  exact hu.ne_zero

/-- Explicit bijection between `Kˣ × (Fin m → K)` and `(Residue K (X ^ (m + 1)))ˣ`. -/
def residueUnitEquiv (K : Type*) [Field K] (m : ℕ) :
    (Kˣ × (Fin m → K)) ≃ (Residue K ((X : K[X]) ^ (m + 1)))ˣ where
  toFun v :=
    (isUnit_mk_of_coeff_zero_ne m (unitRepPoly m v)
      (by rw [unitRepPoly_coeff_zero]; exact v.1.ne_zero)).unit
  invFun h :=
    let P := Classical.choose (Ideal.Quotient.mk_surjective h.val)
    let hP : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) P = h.val :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective h.val)
    (Units.mk0 (P.coeff 0) (residue_rep_coeff_zero_ne m h P hP),
      fun i : Fin m => P.coeff (i.val + 1))
  left_inv v := by
    let h := (isUnit_mk_of_coeff_zero_ne m (unitRepPoly m v)
      (by rw [unitRepPoly_coeff_zero]; exact v.1.ne_zero)).unit
    let P := Classical.choose (Ideal.Quotient.mk_surjective h.val)
    have hP : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) P =
        Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) (unitRepPoly m v) :=
      (Classical.choose_spec (Ideal.Quotient.mk_surjective h.val)).trans (IsUnit.unit_spec _)
    have hdvd : (X : K[X]) ^ (m + 1) ∣ P - unitRepPoly m v :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub, hP, sub_self]))
    have hcoeff : ∀ j < m + 1, P.coeff j = (unitRepPoly m v).coeff j := by
      intro j hj
      have h0 := (X_pow_dvd_iff.mp hdvd) j hj
      rw [coeff_sub] at h0
      exact sub_eq_zero.mp h0
    refine Prod.ext ?_ ?_
    · apply Units.ext
      change P.coeff 0 = v.1.val
      rw [hcoeff 0 (Nat.succ_pos m), unitRepPoly_coeff_zero]
    · funext i
      change P.coeff (i.val + 1) = v.2 i
      rw [hcoeff (i.val + 1) (Nat.succ_lt_succ i.isLt), unitRepPoly_coeff_succ]
  right_inv h := by
    let P := Classical.choose (Ideal.Quotient.mk_surjective h.val)
    have hP : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) P = h.val :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective h.val)
    let v : Kˣ × (Fin m → K) :=
      (Units.mk0 (P.coeff 0) (residue_rep_coeff_zero_ne m h P hP),
        fun i : Fin m => P.coeff (i.val + 1))
    have hv0 : (unitRepPoly m v).coeff 0 ≠ 0 := by
      rw [unitRepPoly_coeff_zero]
      exact v.1.ne_zero
    apply Units.ext
    change ((isUnit_mk_of_coeff_zero_ne m (unitRepPoly m v) hv0).unit :
      Residue K ((X : K[X]) ^ (m + 1))) = h.val
    rw [IsUnit.unit_spec, ← hP]
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro j hj
    rw [coeff_sub]
    cases j with
    | zero =>
      rw [unitRepPoly_coeff_zero]
      simp [v]
    | succ k =>
      have hk : k < m := Nat.lt_of_succ_lt_succ hj
      rw [unitRepPoly_coeff_succ m v ⟨k, hk⟩]
      simp [v]

theorem mk_unitRepPoly_symm (K : Type*) [Field K] (m : ℕ)
    (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) :
    Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)})
      (unitRepPoly m ((residueUnitEquiv K m).symm h)) = h.val := by
  have h1 := congrArg Units.val ((residueUnitEquiv K m).apply_symm_apply h)
  exact (IsUnit.unit_spec _).symm.trans h1

def residueUnitsFintype (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Residue K ((X : K[X]) ^ (m + 1)))ˣ :=
  Fintype.ofEquiv (Kˣ × (Fin m → K)) (residueUnitEquiv K m)

theorem residueUnits_card_eq_langRank (K : Type*) [Field K] [Fintype K]
    (q m : ℕ) (hqK : q = Fintype.card K)
    [Fintype (Residue K ((X : K[X]) ^ (m + 1)))ˣ] :
    Fintype.card (Residue K ((X : K[X]) ^ (m + 1)))ˣ = langRank q m := by
  rw [Fintype.card_congr (residueUnitEquiv K m).symm, Fintype.card_prod,
    Fintype.card_units, Fintype.card_fun, Fintype.card_fin, ← hqK]
  rfl

/-- Tame scalar parameter `c₀ = (A(0))⁻¹` associated to a residue unit label `h`. -/
def labelC0 (K : Type*) [Field K] (m : ℕ) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) : K :=
  (((residueUnitEquiv K m).symm h).1.val)⁻¹

theorem labelC0_pow (K : Type*) [Field K] [Fintype K] (q m : ℕ)
    (hqK : q = Fintype.card K) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) :
    (labelC0 K m h) ^ (q - 1) = 1 := by
  rw [hqK]
  exact FiniteField.pow_card_sub_one_eq_one _
    (inv_ne_zero ((residueUnitEquiv K m).symm h).1.ne_zero)

/-- Principal-unit polynomial `c₀ * unitRepPoly(h)` with constant term `1`. -/
def labelAPoly (K : Type*) [Field K] (m : ℕ) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) : K[X] :=
  C (labelC0 K m h) * unitRepPoly m ((residueUnitEquiv K m).symm h)

/-- Wild twist coefficients `a_j = coeff_j(labelAPoly h)` associated to a label `h`. -/
def labelA (K : Type*) [Field K] (m : ℕ) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) (j : ℕ) : K :=
  (labelAPoly K m h).coeff j

theorem labelA_zero (K : Type*) [Field K] (m : ℕ) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) :
    labelA K m h 0 = 1 := by
  simp only [labelA, labelAPoly, coeff_C_mul, unitRepPoly_coeff_zero, labelC0]
  exact inv_mul_cancel₀ ((residueUnitEquiv K m).symm h).1.ne_zero

theorem labelA_fix (K : Type*) [Field K] [Fintype K] (q m : ℕ)
    (hqK : q = Fintype.card K) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) (t : ℕ) :
    (labelA K m h t) ^ q = labelA K m h t := by
  rw [hqK]
  exact FiniteField.pow_card (labelA K m h t)

#print axioms mk_unitRepPoly_symm
#print axioms residueUnits_card_eq_langRank
#print axioms labelC0_pow
#print axioms labelA_zero
#print axioms labelA_fix

end
end BinaryPrimeSums.LangTorsor
