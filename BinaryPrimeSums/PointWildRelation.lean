/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerTwist

@[expose] public section

open Polynomial

namespace BinaryPrimeSums.LangTorsor

theorem point_wild_recurrence {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (u : E)
    (hqK : q = Fintype.card K) (P : LangTower K q hq m →+* E)
    (hP : P.comp (langTowerBaseMap K q hq m) = eval₂RingHom (algebraMap K E) u) :
    P (langStageW K q hq m 0) = 1 ∧
      ∀ t < m, P (langStageW K q hq m (t + 1)) ^ Fintype.card K -
        P (langStageW K q hq m (t + 1)) = -u * P (langStageW K q hq m t) := by
  have hu : P (langStage K q hq m).u = u := by
    rw [← langTowerBaseMap_X]
    have he := DFunLike.congr_fun hP X
    change P (langTowerBaseMap K q hq m X) = eval₂ (algebraMap K E) u X at he
    rw [eval₂_X] at he
    exact he
  refine ⟨by rw [langStageW_zero, map_one], ?_⟩
  intro t ht
  have hr := congrArg P (langStageW_rel K q hq ht)
  simp only [map_pow, map_sub, map_mul, map_neg, hu] at hr
  calc
    _ = P (langStageW K q hq m (t + 1)) ^ q -
        P (langStageW K q hq m (t + 1)) := by
      exact congrArg (fun n => P (langStageW K q hq m (t + 1)) ^ n -
        P (langStageW K q hq m (t + 1))) hqK.symm
    _ = _ := hr

#print axioms point_wild_recurrence

end BinaryPrimeSums.LangTorsor
