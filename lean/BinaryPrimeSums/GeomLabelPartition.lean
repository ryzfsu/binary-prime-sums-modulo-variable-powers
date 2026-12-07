/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.FixedSubfield
public import BinaryPrimeSums.ResidueLabelCard
public import BinaryPrimeSums.OrbitPartition

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

noncomputable section
open Classical

theorem two_mul_pos {r : ℕ} (hr : 0 < r) : 0 < 2 * r := by omega

def fixedSubfieldUnitsFintype (K : Type*) [Field K] [Fintype K]
    (d : ℕ) (hd : 0 < d) : Fintype (fixedSubfield K d hd)ˣ :=
  letI : Fintype (fixedSubfield K d hd) := fixedSubfieldFintype K d hd
  Fintype.ofFinite _

/-- Geometric label fibre in `AlgebraicClosure K` arising from `Lˣ` for the degree-`2r`
fixed subfield `L = fixedSubfield K (2 * r)`. -/
def geomFibre (K : Type*) [Field K] [Fintype K]
    (m r : ℕ) (hr : 0 < r) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) :
    Finset (AlgebraicClosure K) :=
  letI : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr)) :=
    fixedSubfieldFintype K (2 * r) (two_mul_pos hr)
  letI : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr))ˣ :=
    fixedSubfieldUnitsFintype K (2 * r) (two_mul_pos hr)
  ((Finset.univ : Finset (fixedSubfield K (2 * r) (two_mul_pos hr))ˣ).filter (fun u =>
    frobeniusLabel (Additive.ofMul : (Residue K ((X : K[X]) ^ (m + 1)))ˣ ≃
      Additive (Residue K ((X : K[X]) ^ (m + 1)))ˣ) u = h)).image
    (fun u => (u.val : AlgebraicClosure K))

theorem geomFibre_ne_zero (K : Type*) [Field K] [Fintype K]
    (m r : ℕ) (hr : 0 < r) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ) :
    ∀ u ∈ geomFibre K m r hr h, u ≠ 0 := by
  intro u hu
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  intro h0
  exact x.ne_zero (Subtype.ext h0)

private theorem geomFibre_card_eq (K : Type*) [Field K] [Fintype K]
    (m r : ℕ) (hr : 0 < r) (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ)
    [instL : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr))]
    [instU : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr))ˣ] :
    (geomFibre K m r hr h).card =
      ((Finset.univ : Finset (fixedSubfield K (2 * r) (two_mul_pos hr))ˣ).filter (fun u =>
        frobeniusLabel (Additive.ofMul : (Residue K ((X : K[X]) ^ (m + 1)))ˣ ≃
          Additive (Residue K ((X : K[X]) ^ (m + 1)))ˣ) u = h)).card := by
  have hL : instL = fixedSubfieldFintype K (2 * r) (two_mul_pos hr) := Subsingleton.elim _ _
  subst hL
  have hU : instU = fixedSubfieldUnitsFintype K (2 * r) (two_mul_pos hr) := Subsingleton.elim _ _
  subst hU
  dsimp only [geomFibre]
  apply Finset.card_image_of_injective
  intro x y hxy
  exact Units.ext (Subtype.ext hxy)

theorem geomFibre_sum_card (K : Type*) [Field K] [Fintype K]
    (m r : ℕ) (hr : 0 < r) [Fintype (Residue K ((X : K[X]) ^ (m + 1)))ˣ] :
    ∑ h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ, (geomFibre K m r hr h).card =
      (Fintype.card K ^ r) ^ 2 - 1 := by
  letI : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr)) :=
    fixedSubfieldFintype K (2 * r) (two_mul_pos hr)
  let L := fixedSubfield K (2 * r) (two_mul_pos hr)
  let labels : (Residue K ((X : K[X]) ^ (m + 1)))ˣ ≃
      Additive (Residue K ((X : K[X]) ^ (m + 1)))ˣ := Additive.ofMul
  have hsum : (∑ h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ, (geomFibre K m r hr h).card) =
      ∑ u : Lˣ, (1 : ℕ) := by
    have h1 := sum_twisted_fiber_counts (E := Lˣ) (R := ℕ) (frobeniusLabel labels) (fun _ => 1)
    simp only [Nat.cast_id, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact geomFibre_card_eq K m r hr h
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_units, fixedSubfield_card K (2 * r) (two_mul_pos hr), Nat.mul_comm 2 r, pow_mul]

theorem geomFibre_dictionary (K : Type*) [Field K] [Fintype K]
    (m r : ℕ) (hr : 0 < r) [Fintype (Residue K ((X : K[X]) ^ (m + 1)))ˣ]
    (χ : DirichletChar K ((X : K[X]) ^ (m + 1))) :
    letI : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr)) :=
      fixedSubfieldFintype K (2 * r) (two_mul_pos hr)
    (∑ y : fixedSubfield K (2 * r) (two_mul_pos hr),
      hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)) =
      ∑ h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ,
        χ (Additive.ofMul h) * ((geomFibre K m r hr h).card : ℂ) := by
  letI : Fintype (fixedSubfield K (2 * r) (two_mul_pos hr)) :=
    fixedSubfieldFintype K (2 * r) (two_mul_pos hr)
  rw [sum_normLinear_eq_label_counts (Nat.succ_pos m) χ
    (Additive.ofMul : (Residue K ((X : K[X]) ^ (m + 1)))ˣ ≃
      Additive (Residue K ((X : K[X]) ^ (m + 1)))ˣ)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← geomFibre_card_eq K m r hr h]

#print axioms geomFibre_ne_zero
#print axioms geomFibre_sum_card
#print axioms geomFibre_dictionary

end
end BinaryPrimeSums.LangTorsor
