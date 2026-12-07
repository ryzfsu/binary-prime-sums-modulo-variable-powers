/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ResidueResidueSize
public import BinaryPrimeSums.Core.CrtSplit

@[expose] public section

open Polynomial
open scoped Classical

namespace BinaryPrimeSums.ResidueClasses

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

private abbrev XResidue (K : Type*) [Field K] (k : ℕ) :=
  Residue K ((X : Poly K) ^ k)

private def xpowConstant {k : ℕ} (hk : 0 < k) : XResidue K k →+* K :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, map_pow]
    simp [hk.ne'])

@[simp] private theorem xpowConstant_mk {k : ℕ} (hk : 0 < k) (A : Poly K) :
    xpowConstant hk (residueMap ((X : Poly K) ^ k) A) = A.coeff 0 := rfl

private theorem xpowConstant_surjective {k : ℕ} (hk : 0 < k) :
    Function.Surjective (xpowConstant (K := K) hk) := by
  intro a
  exact ⟨residueMap ((X : Poly K) ^ k) (C a), by simp⟩

private theorem xpowConstant_nilpotent {k : ℕ} (hk : 0 < k) (a : XResidue K k)
    (ha : xpowConstant hk a = 0) : IsNilpotent a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr ha
  use k
  rw [map_mul, mul_pow, ← map_pow]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_mul]

private theorem xpowConstant_fiber_card {k : ℕ} (hk : 0 < k) :
    Nat.card {x : XResidue K k // xpowConstant hk x = 0} = Fintype.card K ^ (k - 1) := by
  let f := xpowConstant (K := K) hk
  let s : K →+* XResidue K k := (residueMap ((X : Poly K) ^ k)).comp C
  have hs (a : K) : f (s a) = a := by simp [f, s]
  let e : XResidue K k ≃ {x : XResidue K k // f x = 0} × K :=
    { toFun := fun x => (⟨x - s (f x), by simp [hs]⟩, f x)
      invFun := fun p => p.1.val + s p.2
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := by
        intro p
        have hp : f (p.1.val + s p.2) = p.2 := by simp [p.1.property, hs]
        apply Prod.ext
        · apply Subtype.ext
          change p.1.val + s p.2 - s (f (p.1.val + s p.2)) = p.1.val
          rw [hp, add_sub_cancel_right]
        · exact hp }
  have h := Nat.card_congr e
  rw [natCard_residue ((X : Poly K) ^ k) (pow_ne_zero _ X_ne_zero),
    Polynomial.natDegree_X_pow, Nat.card_prod, Nat.card_eq_fintype_card (α := K)] at h
  have hp : Fintype.card K ^ k = Fintype.card K ^ (k - 1) * Fintype.card K := by
    conv_lhs => rw [show k = k - 1 + 1 by omega]
    exact pow_succ _ _
  rw [hp] at h
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h.symm

/-- Count all ordered unit decompositions in the residue class of A modulo X to a positive power. -/
theorem xpow_split_card {k : ℕ} (hk : 0 < k) (A : Poly K) :
    Nat.card {u : (Residue K ((X : Poly K) ^ k))ˣ //
      IsUnit (residueMap ((X : Poly K) ^ k) A - u.val)} =
      Fintype.card K ^ (k - 1) * (Fintype.card K - (if A.coeff 0 = 0 then 1 else 2)) := by
  classical
  rw [Nat.card_congr (unitSplitEquiv _),
    field_lift_split_count (xpowConstant hk) (xpowConstant_surjective hk) (xpowConstant_nilpotent hk),
    xpowConstant_fiber_card hk, xpowConstant_mk]

/-- Count units modulo X to a positive power by counting splits of zero. -/
theorem xpow_units_card {k : ℕ} (hk : 0 < k) :
    Nat.card (Residue K ((X : Poly K) ^ k))ˣ = Fintype.card K ^ (k - 1) * (Fintype.card K - 1) := by
  let e : (XResidue K k)ˣ ≃ {u : (XResidue K k)ˣ //
      IsUnit (residueMap ((X : Poly K) ^ k) (0 : Poly K) - u.val)} :=
    { toFun := fun u => ⟨u, by rw [map_zero, zero_sub]; exact u.isUnit.neg⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e]
  simpa using xpow_split_card hk (0 : Poly K)

/-- Every residue excludes at most two choices for the first constant coefficient. -/
theorem xpow_split_card_lower {k : ℕ} (hk : 0 < k) (A : Poly K) :
    Fintype.card K ^ (k - 1) * (Fintype.card K - 2) ≤
      Nat.card {u : (Residue K ((X : Poly K) ^ k))ˣ //
        IsUnit (residueMap ((X : Poly K) ^ k) A - u.val)} := by
  rw [xpow_split_card hk]
  apply Nat.mul_le_mul_left
  split <;> omega

#print axioms xpow_split_card
#print axioms xpow_units_card
#print axioms xpow_split_card_lower

end
end BinaryPrimeSums.ResidueClasses
