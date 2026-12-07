/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTower

@[expose] public section

open Module Polynomial

namespace BinaryPrimeSums.LangTorsor

variable {F E : Type*} [Field F] [Field E] (f : F →+* E) (q : ℕ) (hq : 2 ≤ q)

theorem map_stepPoly {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (d : ℕ) (c a : R) :
    (stepPoly d c a).map g = stepPoly d (g c) (g a) := by
  simp [stepPoly]

/-- A map of coefficient fields extends through every monic stage. -/
noncomputable def towerBaseChange :
    (m : ℕ) → {g : LangTower F q hq m →+* LangTower E q hq m //
      g (langStage F q hq m).u = (langStage E q hq m).u ∧
      g (langStage F q hq m).prev = (langStage E q hq m).prev ∧
      ∀ x : F[X], g (langTowerBaseMap F q hq m x) = langTowerBaseMap E q hq m (x.map f)}
  | 0 => by
      let p := stepPoly (q - 1) 0 (-Polynomial.X : F[X])
      let r := stepPoly (q - 1) 0 (-Polynomial.X : E[X])
      let g := Polynomial.mapRingHom f
      have hmap : p.map g = r := by simp [p, r, g, map_stepPoly]
      have hdvd : r ∣ p.map g := hmap.symm ▸ dvd_rfl
      change {h : AdjoinRoot p →+* AdjoinRoot r //
        h (AdjoinRoot.of p X) = AdjoinRoot.of r X ∧ h 1 = 1 ∧
        ∀ x : F[X], h (AdjoinRoot.of p x) = AdjoinRoot.of r (x.map f)}
      exact ⟨AdjoinRoot.map g p r hdvd, by simp [g]⟩
  | m + 1 => by
      let t := langStage F q hq m
      let v := langStage E q hq m
      let p := stepPoly q 1 (-t.u * t.prev)
      let r := stepPoly q 1 (-v.u * v.prev)
      let g := towerBaseChange m
      have hmap : p.map g.val = r := by
        rw [map_stepPoly]
        simpa [p, r, t, v, g.property.1, g.property.2.1]
      have hdvd : r ∣ p.map g.val := hmap.symm ▸ dvd_rfl
      change {h : AdjoinRoot p →+* AdjoinRoot r //
        h (AdjoinRoot.of p t.u) = AdjoinRoot.of r v.u ∧
        h (AdjoinRoot.root p) = AdjoinRoot.root r ∧
        ∀ x : F[X],
          h (AdjoinRoot.of p (langTowerBaseMap F q hq m x)) =
            AdjoinRoot.of r (langTowerBaseMap E q hq m (x.map f))}
      refine ⟨AdjoinRoot.map g.val p r hdvd, ?_, by simp, ?_⟩
      · rw [AdjoinRoot.map_of, g.property.1]
      · intro x
        rw [AdjoinRoot.map_of, g.property.2.2]

theorem towerBaseChange_basis (m : ℕ) (i : TowerDigit q m) :
    (towerBaseChange f q hq m).val (langPiBasis F q hq m i) = langPiBasis E q hq m i := by
  induction m with
  | zero =>
      rw [langPiBasis_zero_apply, langPiBasis_zero_apply]
      let p := stepPoly (q - 1) 0 (-Polynomial.X : F[X])
      let r := stepPoly (q - 1) 0 (-Polynomial.X : E[X])
      let g := Polynomial.mapRingHom f
      have hmap : p.map g = r := by simp [p, r, g, map_stepPoly]
      have hdvd : r ∣ p.map g := hmap.symm ▸ dvd_rfl
      change AdjoinRoot.map g p r hdvd (AdjoinRoot.root p ^ (i.1 : ℕ)) =
        AdjoinRoot.root r ^ (i.1 : ℕ)
      rw [map_pow, AdjoinRoot.map_root]
  | succ m ih =>
      obtain ⟨⟨i, j⟩, rfl⟩ := (towerDigitSucc q m).surjective i
      rw [langPiBasis_succ_apply, langPiBasis_succ_apply]
      let t := langStage F q hq m
      let v := langStage E q hq m
      let p := stepPoly q 1 (-t.u * t.prev)
      let r := stepPoly q 1 (-v.u * v.prev)
      let g := towerBaseChange f q hq m
      have hmap : p.map g.val = r := by
        rw [map_stepPoly]
        simp [p, r, t, v, g.property.1, g.property.2.1]
      have hdvd : r ∣ p.map g.val := hmap.symm ▸ dvd_rfl
      change AdjoinRoot.map g.val p r hdvd
        (AdjoinRoot.of p (langPiBasis F q hq m i) * AdjoinRoot.root p ^ (j : ℕ)) =
          AdjoinRoot.of r (langPiBasis E q hq m i) * AdjoinRoot.root r ^ (j : ℕ)
      rw [map_mul, map_pow, AdjoinRoot.map_of, AdjoinRoot.map_root, ih]

#print axioms towerBaseChange
#print axioms towerBaseChange_basis

end BinaryPrimeSums.LangTorsor
