/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerMultiplicativeWeights
public import BinaryPrimeSums.WeightedDetBound

@[expose] public section

open Module Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

private theorem basisMonomials_repr_apply {F : Type*} [Field F] (p : F[X]) (n : ℕ) :
    (Polynomial.basisMonomials F).repr p n = p.coeff n := by
  classical
  let b₁ := Polynomial.basisMonomials F
  have hp : (∑ k ∈ (b₁.repr p).support, (b₁.repr p k) • b₁ k) = p :=
    b₁.linearCombination_repr p
  have hcoeff := congrArg (fun q : F[X] => q.coeff n) hp
  rw [Polynomial.finsetSum_coeff] at hcoeff
  rw [← hcoeff]
  have hterm : ∀ k : ℕ, ((b₁.repr p k) • b₁ k).coeff n = if n = k then b₁.repr p k else 0 := by
    intro k
    have hbk : b₁ k = (X : F[X]) ^ k := by
      rw [show b₁ k = monomial k (1 : F) from congrFun (Polynomial.coe_basisMonomials F) k,
        ← X_pow_eq_monomial]
    rw [hbk, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hn : n ∈ (b₁.repr p).support
  · rw [Finset.sum_eq_single n]
    · simp only [ite_true]
      rfl
    · intro k _ hkn
      simp [Ne.symm hkn]
    · intro hnot
      exact False.elim (hnot hn)
  · rw [Finsupp.notMem_support_iff.mp hn]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hnk : n ≠ k := fun h => hn (h ▸ hk)
    simp [hnk]

set_option backward.isDefEq.respectTransparency false in
private theorem langMonomialBasis_repr_apply (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (m : ℕ)
    (z : LangTower F q hq m) (n : ℕ) (i : TowerDigit q m) :
    (langMonomialBasis F q hq m).repr z (n, i) = ((langPiBasis F q hq m).repr z i).coeff n := by
  classical
  letI : IsScalarTower F F[X] (LangTower F q hq m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b₁ := Polynomial.basisMonomials F
  let b₂ := langPiBasis F q hq m
  let bm := langMonomialBasis F q hq m
  have hz : z = ∑ k : TowerDigit q m, ∑ r ∈ (b₁.repr (b₂.repr z k)).support,
      (b₁.repr (b₂.repr z k) r) • bm (r, k) := by
    conv_lhs => rw [← b₂.sum_repr z]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (∑ r ∈ (b₁.repr (b₂.repr z k)).support, (b₁.repr (b₂.repr z k) r) • b₁ r) =
        b₂.repr z k := b₁.linearCombination_repr (b₂.repr z k)
    conv_lhs => rw [← hp]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    change ((b₁.repr (b₂.repr z k) r) • b₁ r) • b₂ k =
      (b₁.repr (b₂.repr z k) r) • (b₁.smulTower b₂ (r, k))
    rw [Basis.smulTower_apply, smul_assoc]
  change bm.repr z (n, i) = (b₂.repr z i).coeff n
  conv_lhs => rw [hz]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hn : n ∈ (b₁.repr (b₂.repr z i)).support
    · rw [Finset.sum_eq_single n]
      · rw [Finsupp.single_apply, ite_eq_left rfl]
        exact basisMonomials_repr_apply (b₂.repr z i) n
      · intro r _ hrn
        have hne : (r, i) ≠ (n, i) := fun h => hrn (by cases h; rfl)
        rw [Finsupp.single_apply, ite_eq_right hne]
      · intro hnot
        exact False.elim (hnot hn)
    · rw [← basisMonomials_repr_apply, show (Polynomial.basisMonomials F).repr (b₂.repr z i) n = 0
        from Finsupp.notMem_support_iff.mp hn]
      apply Finset.sum_eq_zero
      intro r hr
      have hne : (r, i) ≠ (n, i) := fun h => hn (by cases h; exact hr)
      rw [Finsupp.single_apply, ite_eq_right hne]
  · intro k _ hki
    apply Finset.sum_eq_zero
    intro r _
    have hne : (r, k) ≠ (n, i) := fun h => hki (by cases h; rfl)
    rw [Finsupp.single_apply, ite_eq_right hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

set_option backward.isDefEq.respectTransparency false in
private theorem langMonomialBasis_zero_eq (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (m : ℕ)
    (j : TowerDigit q m) :
    langMonomialBasis F q hq m (0, j) = langPiBasis F q hq m j := by
  letI : IsScalarTower F F[X] (LangTower F q hq m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change ((Polynomial.basisMonomials F).smulTower (langPiBasis F q hq m)) (0, j) = _
  rw [Basis.smulTower_apply]
  have hmono : (Polynomial.basisMonomials F) 0 = (1 : F[X]) := by
    rw [show (Polynomial.basisMonomials F) 0 = monomial 0 (1 : F) from
      congrFun (Polynomial.coe_basisMonomials F) 0, ← X_pow_eq_monomial, pow_zero]
  rw [hmono, one_smul]

/-- Norm degree bound on the Lang tower:
if `towerWeightedDegree y ≤ D`, then the relative norm polynomial `det (leftMulMatrix b y)`
has `natDegree ≤ D`. -/
theorem towerWeightedDegree_norm_natDegree_le
    (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (m : ℕ)
    (y : LangTower F q hq m) (D : ℕ)
    (hy : towerWeightedDegree F q m hq y ≤ (D : WithBot ℕ)) :
    (Algebra.leftMulMatrix (langPiBasis F q hq m) y).det.natDegree ≤ D := by
  classical
  have hN : 0 < langRank q m := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hcard : Fintype.card (TowerDigit q m) = langRank q m := by
    simp [TowerDigit, langRank]
  refine WittTower.weighted_det_natDegree_le (langRank q m) hN hcard
    (fun i : TowerDigit q m => langBasisWeight q m i.1 i.2) D
    (Algebra.leftMulMatrix (langPiBasis F q hq m) y) ?_
  intro i j hMij
  have hEntry : Algebra.leftMulMatrix (langPiBasis F q hq m) y i j =
      (langPiBasis F q hq m).repr (y * langPiBasis F q hq m j) i := by
    simp [Algebra.leftMulMatrix_eq_repr_mul]
  let p : F[X] := Algebra.leftMulMatrix (langPiBasis F q hq m) y i j
  have hp_ne : p ≠ 0 := hMij
  have hlead_ne : p.coeff p.natDegree ≠ 0 := by
    change p.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hmem : (p.natDegree, i) ∈
      ((langMonomialBasis F q hq m).repr (y * langPiBasis F q hq m j)).support := by
    rw [Finsupp.mem_support_iff, langMonomialBasis_repr_apply, ← hEntry]
    exact hlead_ne
  have hle_prod : (Bombieri.weight q m (p.natDegree, i) : WithBot ℕ) ≤
      towerWeightedDegree F q m hq (y * langPiBasis F q hq m j) := by
    unfold towerWeightedDegree
    exact Finset.le_sup (f := fun k => (Bombieri.weight q m k : WithBot ℕ)) hmem
  have hbj : towerWeightedDegree F q m hq (langPiBasis F q hq m j) =
      (langBasisWeight q m j.1 j.2 : WithBot ℕ) := by
    rw [← langMonomialBasis_zero_eq F q hq m j, towerWeightedDegree_monomial]
    simp [Bombieri.weight]
  have hle_sum : (Bombieri.weight q m (p.natDegree, i) : WithBot ℕ) ≤
      ((D + langBasisWeight q m j.1 j.2 : ℕ) : WithBot ℕ) := by
    calc
      (Bombieri.weight q m (p.natDegree, i) : WithBot ℕ)
          ≤ towerWeightedDegree F q m hq (y * langPiBasis F q hq m j) := hle_prod
      _ = towerWeightedDegree F q m hq y +
            towerWeightedDegree F q m hq (langPiBasis F q hq m j) :=
          towerWeightedDegree_mul F q hq m y (langPiBasis F q hq m j)
      _ ≤ (D : WithBot ℕ) + (langBasisWeight q m j.1 j.2 : WithBot ℕ) := by
          rw [hbj]
          exact add_le_add hy le_rfl
      _ = ((D + langBasisWeight q m j.1 j.2 : ℕ) : WithBot ℕ) := by
          exact (WithBot.coe_add D (langBasisWeight q m j.1 j.2)).symm
  exact WithBot.coe_le_coe.mp hle_sum

#print axioms towerWeightedDegree_norm_natDegree_le

end BinaryPrimeSums.LangTorsor
