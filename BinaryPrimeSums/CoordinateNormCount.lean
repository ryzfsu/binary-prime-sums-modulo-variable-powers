/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace BinaryPrimeSums.LangBombieri
open Polynomial

open Polynomial
open scoped BigOperators

section CoordinateFactorization

/-- **Coordinate factorization**: In a free `F[X]`-module `A` with basis `b`,
if `(X - C u₀) ∣ y` for every `u₀ ∈ S`, then `(∏ u₀ ∈ S, (X - C u₀)) ∣ y` in `A`. -/
theorem coord_prod_dvd_of_linear_dvd {F A ι : Type*} [Field F] [DecidableEq F]
    [CommRing A] [Algebra F[X] A] [Fintype ι]
    (b : Module.Basis ι F[X] A) (S : Finset F) (y : A)
    (hy : ∀ u₀ ∈ S, ∃ z : A, y = (Polynomial.X - Polynomial.C u₀) • z) :
    ∃ y'' : A, y = (∏ u₀ ∈ S, (Polynomial.X - Polynomial.C u₀)) • y'' := by
  have hdvd_coord : ∀ (i : ι) (u₀ : F), u₀ ∈ S →
      (Polynomial.X - Polynomial.C u₀) ∣ b.repr y i := by
    intro i u₀ hu₀
    obtain ⟨z, hz⟩ := hy u₀ hu₀
    refine ⟨b.repr z i, ?_⟩
    have := congrArg (fun a => b.repr a i) hz
    simpa [map_smul] using this
  have hcop : Pairwise (fun u₀ u₁ : F =>
      IsCoprime (Polynomial.X - Polynomial.C u₀) (Polynomial.X - Polynomial.C u₁)) := by
    intro u₀ u₁ hne
    refine ⟨-Polynomial.C ((u₀ - u₁)⁻¹), Polynomial.C ((u₀ - u₁)⁻¹), ?_⟩
    have hsub : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hne
    calc
      -Polynomial.C ((u₀ - u₁)⁻¹) * (Polynomial.X - Polynomial.C u₀) +
          Polynomial.C ((u₀ - u₁)⁻¹) * (Polynomial.X - Polynomial.C u₁)
          = Polynomial.C ((u₀ - u₁)⁻¹ * (u₀ - u₁)) := by
        simp only [map_sub, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
  have hprod_dvd : ∀ i : ι, (∏ u₀ ∈ S, (Polynomial.X - Polynomial.C u₀)) ∣ b.repr y i :=
    fun i => Finset.prod_dvd_of_coprime (fun u₀ _ u₁ _ hne => hcop hne) (hdvd_coord i)
  choose q hq using hprod_dvd
  refine ⟨∑ i : ι, q i • b i, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [← b.sum_repr y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq i, smul_smul]

/-- **Opus Lemma A6**: `det (leftMulMatrix b (g • y)) = g ^ |ι| * det (leftMulMatrix b y)`. -/
theorem det_smul_leftMulMatrix {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (g : R) (y : A) :
    (Algebra.leftMulMatrix b (g • y)).det = g ^ Fintype.card ι * (Algebra.leftMulMatrix b y).det := by
  rw [map_smul, Matrix.det_smul]

/-- **Norm multiplicity**: Combining `coord_prod_dvd_of_linear_dvd` and
`det_smul_leftMulMatrix`, if `det (leftMulMatrix b y) ≠ 0`, then `|ι| * S.card ≤ natDegree (det M_y)`. -/
theorem card_fiber_mul_le_natDegree_norm {F A ι : Type*} [Field F] [DecidableEq F]
    [CommRing A] [Algebra F[X] A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F[X] A) (S : Finset F) (y : A)
    (hy_ne : (Algebra.leftMulMatrix b y).det ≠ 0)
    (hy : ∀ u₀ ∈ S, ∃ z : A, y = (Polynomial.X - Polynomial.C u₀) • z) :
    Fintype.card ι * S.card ≤ (Algebra.leftMulMatrix b y).det.natDegree := by
  obtain ⟨y'', hy''⟩ := coord_prod_dvd_of_linear_dvd b S y hy
  let G : F[X] := ∏ u₀ ∈ S, (Polynomial.X - Polynomial.C u₀)
  have hdet_eq : (Algebra.leftMulMatrix b y).det =
      G ^ Fintype.card ι * (Algebra.leftMulMatrix b y'').det := by
    rw [hy'', det_smul_leftMulMatrix]
  have hdvd : G ^ Fintype.card ι ∣ (Algebra.leftMulMatrix b y).det :=
    ⟨(Algebra.leftMulMatrix b y'').det, hdet_eq⟩
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hy_ne
  have hG_ne : G ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u₀ _ => Polynomial.X_sub_C_ne_zero u₀
  have hG_deg : G.natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ (fun u₀ _ => Polynomial.X_sub_C_ne_zero u₀)]
    simp
  have hpow_deg : (G ^ Fintype.card ι).natDegree = Fintype.card ι * S.card := by
    rw [Polynomial.natDegree_pow, hG_deg]
  rwa [hpow_deg] at hdeg_le

end CoordinateFactorization

end BinaryPrimeSums.LangBombieri

#print axioms BinaryPrimeSums.LangBombieri.coord_prod_dvd_of_linear_dvd
#print axioms BinaryPrimeSums.LangBombieri.det_smul_leftMulMatrix
#print axioms BinaryPrimeSums.LangBombieri.card_fiber_mul_le_natDegree_norm

namespace BinaryPrimeSums.LangBombieri
open Polynomial

/-- A polynomial recording the norm may be computed in the base field,
then transported to the fibre field for the degree lower bound. -/
theorem card_fiber_mul_le_base_norm_degree {K F A ι : Type*}
    [Field K] [Field F] [Algebra K F] [DecidableEq F]
    [CommRing A] [Algebra F[X] A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F[X] A) (s : Finset F) (y : A)
    (baseNorm : K[X]) (hnorm : baseNorm ≠ 0)
    (heq : (Algebra.leftMulMatrix b y).det = baseNorm.map (algebraMap K F))
    (hy : ∀ u ∈ s, ∃ z : A, y = (Polynomial.X - Polynomial.C u) • z) :
    Fintype.card ι * s.card ≤ baseNorm.natDegree := by
  have hmap : Function.Injective (algebraMap K F) := (algebraMap K F).injective
  have hne : (Algebra.leftMulMatrix b y).det ≠ 0 := by
    rw [heq]
    exact fun hz => hnorm (Polynomial.map_injective _ hmap (hz.trans (Polynomial.map_zero _).symm))
  have h := card_fiber_mul_le_natDegree_norm b s y hne hy
  rw [heq, Polynomial.natDegree_map_eq_of_injective hmap] at h
  exact h

#print axioms card_fiber_mul_le_base_norm_degree

end BinaryPrimeSums.LangBombieri
