/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.TowerFibreUpper
public import BinaryPrimeSums.BombieriMoment

@[expose] public section

open Module Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

private def zeroTowerDigit (q : ℕ) (hq : 2 ≤ q) (m : ℕ) : TowerDigit q m :=
  (⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem langPiBasis_zeroDigit (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) :
    ∀ m : ℕ, langPiBasis F q hq m (zeroTowerDigit q hq m) = 1
  | 0 => by
    rw [langPiBasis_zero_apply]
    simp [zeroTowerDigit]
  | m + 1 => by
    have hsucc : zeroTowerDigit q hq (m + 1) =
        towerDigitSucc q m (zeroTowerDigit q hq m, ⟨0, by omega⟩) := by
      refine Prod.ext rfl ?_
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    rw [hsucc, langPiBasis_succ_apply, langPiBasis_zeroDigit F q hq m]
    simp

set_option backward.isDefEq.respectTransparency false in
theorem towerWeightedDegree_one (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (m : ℕ) :
    towerWeightedDegree F q m hq 1 = 0 := by
  letI : IsScalarTower F F[X] (LangTower F q hq m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : langMonomialBasis F q hq m (0, zeroTowerDigit q hq m) = 1 := by
    change ((Polynomial.basisMonomials F).smulTower (langPiBasis F q hq m))
      (0, zeroTowerDigit q hq m) = 1
    rw [Basis.smulTower_apply]
    have hmono : (Polynomial.basisMonomials F) 0 = (1 : F[X]) := by
      rw [show (Polynomial.basisMonomials F) 0 = monomial 0 (1 : F) from
        congrFun (Polynomial.coe_basisMonomials F) 0, ← X_pow_eq_monomial, pow_zero]
    rw [hmono, one_smul, langPiBasis_zeroDigit]
  rw [← h1, towerWeightedDegree_monomial]
  have hwt : Bombieri.weight q m (0, zeroTowerDigit q hq m) = 0 := by
    simp [Bombieri.weight, langBasisWeight, zeroTowerDigit]
  rw [hwt]
  rfl

#print axioms towerWeightedDegree_one

end BinaryPrimeSums.LangTorsor
