/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerBaseChange

@[expose] public section

open Polynomial

namespace BinaryPrimeSums.LangTorsor

/-- Restriction of a geometric point to the original coefficient-field tower. -/
theorem restrict_geometric_fiber {K E : Type*} [Field K] [Field E] [Algebra K E]
    (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (u : E)
    (P : LangTower E q hq m →+* E)
    (hP : P.comp (langTowerBaseMap E q hq m) = Polynomial.evalRingHom u) :
    (P.comp (towerBaseChange (algebraMap K E) q hq m).val).comp
      (langTowerBaseMap K q hq m) = eval₂RingHom (algebraMap K E) u := by
  apply RingHom.ext
  intro g
  change P ((towerBaseChange (algebraMap K E) q hq m).val
    (langTowerBaseMap K q hq m g)) = _
  rw [(towerBaseChange (algebraMap K E) q hq m).property.2.2]
  have he := DFunLike.congr_fun hP (g.map (algebraMap K E))
  rw [RingHom.comp_apply] at he
  rw [he]
  change (g.map (algebraMap K E)).eval u = _
  rw [eval_map]
  rfl

#print axioms restrict_geometric_fiber

end BinaryPrimeSums.LangTorsor
