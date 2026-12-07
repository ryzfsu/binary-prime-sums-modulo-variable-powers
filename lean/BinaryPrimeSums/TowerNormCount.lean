/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.CoordinateNormCount
public import BinaryPrimeSums.LangTowerBaseChange
public import BinaryPrimeSums.TowerFiber

@[expose] public section

open Polynomial

namespace BinaryPrimeSums.LangTorsor

theorem towerBaseChange_repr {K E : Type*} [Field K] [Field E] (f : K →+* E)
    (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (y : LangTower K q hq m) (i : TowerDigit q m) :
    (langPiBasis E q hq m).repr ((towerBaseChange f q hq m).val y) i =
      ((langPiBasis K q hq m).repr y i).map f := by
  classical
  let b := langPiBasis K q hq m
  let c := langPiBasis E q hq m
  let g := (towerBaseChange f q hq m).val
  have hy : g y = ∑ j, (b.repr y j).map f • c j := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.smul_def, map_mul]
    rw [langTower_algebraMap, langTower_algebraMap,
      (towerBaseChange f q hq m).property.2.2, towerBaseChange_basis]
  change c.repr (g y) i = (b.repr y i).map f
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem towerBaseChange_det {K E : Type*} [Field K] [Field E] (f : K →+* E)
    (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (y : LangTower K q hq m) :
    (Algebra.leftMulMatrix (langPiBasis E q hq m)
      ((towerBaseChange f q hq m).val y)).det =
      (Algebra.leftMulMatrix (langPiBasis K q hq m) y).det.map f := by
  classical
  let M := Algebra.leftMulMatrix (langPiBasis K q hq m) y
  have hM : Algebra.leftMulMatrix (langPiBasis E q hq m)
      ((towerBaseChange f q hq m).val y) = M.map (Polynomial.mapRingHom f) := by
    ext i j : 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, M]
    rw [← towerBaseChange_basis f q hq m j, ← map_mul]
    exact towerBaseChange_repr f q hq m _ i
  rw [hM]
  exact (RingHom.map_det (Polynomial.mapRingHom f) M).symm

theorem tower_fiber_card_mul_le_norm_degree {K E : Type*} [Field K] [Field E]
    [Algebra K E] [IsAlgClosed E] (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hf : 1 ≤ f) (hq : 2 ≤ p ^ f) (m : ℕ) (s : Finset E)
    (hs : ∀ u ∈ s, u ≠ 0) (y : LangTower K (p ^ f) hq m)
    (hnorm : (Algebra.leftMulMatrix (langPiBasis K (p ^ f) hq m) y).det ≠ 0)
    (hy : ∀ u ∈ s, ∀ P : LangTower E (p ^ f) hq m →+* E,
      P.comp (langTowerBaseMap E (p ^ f) hq m) = Polynomial.evalRingHom u →
        P ((towerBaseChange (algebraMap K E) (p ^ f) hq m).val y) = 0) :
    Fintype.card (TowerDigit (p ^ f) m) * s.card ≤
      (Algebra.leftMulMatrix (langPiBasis K (p ^ f) hq m) y).det.natDegree := by
  classical
  apply LangBombieri.card_fiber_mul_le_base_norm_degree
    (langPiBasis E (p ^ f) hq m) s _ _ hnorm (towerBaseChange_det _ _ hq m y)
  intro u hu
  obtain ⟨z, hz⟩ := tower_fiber_dvd E p f hq u hf (hs u hu) m _ (hy u hu)
  refine ⟨z, hz.trans ?_⟩
  rw [Algebra.smul_def, langTower_algebraMap]

#print axioms towerBaseChange_repr
#print axioms towerBaseChange_det
#print axioms tower_fiber_card_mul_le_norm_degree

end BinaryPrimeSums.LangTorsor
