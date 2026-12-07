/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace BinaryPrimeSums.Ternary
noncomputable section
open Polynomial

abbrev Truncated (k : ℕ) := (ZMod 3)[X] ⧸ Ideal.span {(X : (ZMod 3)[X]) ^ k}

abbrev residueMk (k : ℕ) : (ZMod 3)[X] →+* Truncated k :=
  Ideal.Quotient.mk _

def residueConstant {k : ℕ} (hk : 0 < k) : Truncated k →+* ZMod 3 :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, map_pow]
    simp [hk.ne'])

@[simp] theorem residueConstant_mk {k : ℕ} (hk : 0 < k) (f : (ZMod 3)[X]) :
    residueConstant hk (residueMk k f) = f.coeff 0 := rfl

private def constSection (k : ℕ) : ZMod 3 →+* Truncated k :=
  (residueMk k).comp Polynomial.C

@[simp] private theorem residueConstant_section {k : ℕ} (hk : 0 < k) (a : ZMod 3) :
    residueConstant hk (constSection k a) = a := by simp [constSection]

private theorem residue_nilpotent {k : ℕ} (hk : 0 < k) {a : Truncated k}
    (ha : residueConstant hk a = 0) : IsNilpotent a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr ha
  use k
  rw [map_mul, mul_pow, ← map_pow]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_mul]

theorem isUnit_iff_residueConstant_ne_zero {k : ℕ} (hk : 0 < k) (a : Truncated k) :
    IsUnit a ↔ residueConstant hk a ≠ 0 := by
  constructor
  · intro h
    exact (h.map (residueConstant hk)).ne_zero
  · intro ha
    let c := residueConstant hk a
    have hc : IsUnit (constSection k c) := (isUnit_iff_ne_zero.mpr ha).map _
    have hd : IsNilpotent (a - constSection k c) := by
      apply residue_nilpotent hk
      simp [c]
    have hsum := hd.isUnit_add_right_of_commute hc (Commute.all _ _)
    rwa [sub_add_cancel] at hsum

private abbrev ZeroFiber {k : ℕ} (hk : 0 < k) :=
  {a : Truncated k // residueConstant hk a = 0}

private def splitResidue {k : ℕ} (hk : 0 < k) :
    Truncated k ≃ ZMod 3 × ZeroFiber hk where
  toFun a := (residueConstant hk a, ⟨a - constSection k (residueConstant hk a), by simp⟩)
  invFun p := p.2.val + constSection k p.1
  left_inv a := sub_add_cancel _ _
  right_inv p := by
    have h : residueConstant hk (p.2.val + constSection k p.1) = p.1 := by
      simp [p.2.property]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change p.2.val + constSection k p.1 -
        constSection k (residueConstant hk (p.2.val + constSection k p.1)) = p.2.val
      rw [h, add_sub_cancel_right]

private def restoreUnit {k : ℕ} (hk : 0 < k) (p : (ZMod 3)ˣ × ZeroFiber hk) :
    (Truncated k)ˣ :=
  ((isUnit_iff_residueConstant_ne_zero hk _).mpr
    (show residueConstant hk (p.2.val + constSection k p.1.val) ≠ 0 by
      simpa [p.2.property] using p.1.isUnit.ne_zero)).unit

@[simp] private theorem restoreUnit_val {k : ℕ} (hk : 0 < k)
    (p : (ZMod 3)ˣ × ZeroFiber hk) :
    (restoreUnit hk p).val = p.2.val + constSection k p.1.val := IsUnit.unit_spec _

private def splitUnits {k : ℕ} (hk : 0 < k) :
    (Truncated k)ˣ ≃ (ZMod 3)ˣ × ZeroFiber hk where
  toFun u := (Units.map (residueConstant hk) u, (splitResidue hk u.val).2)
  invFun := restoreUnit hk
  left_inv u := by
    apply Units.ext
    rw [restoreUnit_val]
    exact (splitResidue hk).left_inv u.val
  right_inv p := by
    let a := p.2.val + constSection k p.1.val
    have ha : residueConstant hk a = p.1.val := by simp [a, p.2.property]
    have hs : (splitResidue hk a).2 = p.2 :=
      congrArg Prod.snd ((splitResidue hk).right_inv (p.1.val, p.2))
    apply Prod.ext
    · apply Units.ext
      change residueConstant hk (restoreUnit hk p).val = p.1.val
      rwa [restoreUnit_val]
    · change (splitResidue hk (restoreUnit hk p).val).2 = p.2
      rwa [restoreUnit_val]

theorem truncated_card (k : ℕ) : Nat.card (Truncated k) = 3 ^ k := by
  classical
  change Nat.card (AdjoinRoot ((X : (ZMod 3)[X]) ^ k)) = _
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' (monic_X_pow k)).equivFun.toEquiv]
  simp [Nat.card_eq_fintype_card]

private theorem field_units_card : Nat.card (ZMod 3)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr unitsEquivNeZero]
  decide +kernel

theorem truncated_card_three_mul_units {k : ℕ} (hk : 0 < k) :
    3 * Nat.card (Truncated k)ˣ = 2 * Nat.card (Truncated k) := by
  rw [Nat.card_congr (splitUnits hk), Nat.card_congr (splitResidue hk),
    Nat.card_prod, Nat.card_prod, field_units_card, Nat.card_zmod]
  omega

theorem truncated_units_card {k : ℕ} (hk : 0 < k) :
    Nat.card (Truncated k)ˣ = 2 * 3 ^ (k - 1) := by
  have h := truncated_card_three_mul_units hk
  have hp : 3 ^ k = 3 ^ (k - 1) * 3 := by
    conv_lhs => rw [show k = k - 1 + 1 by omega]
    exact pow_succ _ _
  rw [truncated_card, hp, mul_comm (3 ^ (k - 1)) 3] at h
  omega

theorem truncated_admissible {k : ℕ} (hk : 0 < k) [Fintype (Truncated k)]
    (A : Truncated k) :
    ∃ D : Finset (Truncated k),
      (∀ x ∈ D, IsUnit x ∧ IsUnit (A - x)) ∧
      Nat.card (Truncated k)ˣ ≤ 2 * D.card := by
  classical
  let U : Finset (Truncated k) := Finset.univ.filter IsUnit
  let reflect : Truncated k ↪ Truncated k := ⟨fun x => A - x, by
    intro x y h
    exact sub_right_inj.mp h⟩
  let V := U.map reflect
  let D := U ∩ V
  have hU : U.card = Nat.card (Truncated k)ˣ := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact {
      toFun := fun x => (Finset.mem_filter.mp x.property).2.unit
      invFun := fun u => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
      left_inv := fun x => Subtype.ext (IsUnit.unit_spec (Finset.mem_filter.mp x.property).2)
      right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
  have hV : V.card = U.card := Finset.card_map _
  have hTotal := Finset.card_le_univ (U ∪ V)
  rw [← Nat.card_eq_fintype_card] at hTotal
  have hInter := Finset.card_union_add_card_inter U V
  have hRatio := truncated_card_three_mul_units hk
  refine ⟨D, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxU, hxV⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, h⟩ := Finset.mem_map.mp hxV
    have hy' : A - x = y := by
      change A - y = x at h
      rw [← h, sub_sub_cancel]
    refine ⟨(Finset.mem_filter.mp hxU).2, ?_⟩
    rw [hy']
    exact (Finset.mem_filter.mp hy).2
  · change _ ≤ 2 * (U ∩ V).card
    omega

#print axioms truncated_admissible

#print axioms isUnit_iff_residueConstant_ne_zero
#print axioms truncated_card
#print axioms truncated_card_three_mul_units
#print axioms truncated_units_card

end
end BinaryPrimeSums.Ternary
