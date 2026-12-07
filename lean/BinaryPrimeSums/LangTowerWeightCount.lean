/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerWeights

@[expose] public section

namespace BinaryPrimeSums.LangTorsor

open scoped BigOperators

theorem langBasisWeight_mod_surj {q m : ℕ} (hq : 2 ≤ q) (x : ℕ) :
    ∃ (a : Fin (q - 1)) (b : Fin m → Fin q),
      langBasisWeight q m a b ≡ x [MOD (q - 1) * q ^ m] := by
  let N := (q - 1) * q ^ m
  have hN : 0 < N := mul_pos (by omega) (pow_pos (by omega) m)
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let f : Fin (q - 1) × (Fin m → Fin q) → ZMod N := fun p => (langBasisWeight q m p.1 p.2 : ZMod N)
  have hinj : Function.Injective f := by
    intro p₁ p₂ hp
    dsimp [f] at hp
    have hp' := (ZMod.natCast_eq_natCast_iff _ _ _).1 hp
    obtain ⟨h1, h2⟩ := (langBasisWeight_modEq_iff hq p₁.1 p₂.1 p₁.2 p₂.2).mp hp'
    exact Prod.ext h1 h2
  have hcard : Fintype.card (Fin (q - 1) × (Fin m → Fin q)) = Fintype.card (ZMod N) := by
    simp [N, ZMod.card]
  have hsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj (x : ZMod N)
  refine ⟨a, b, ?_⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hab

/-- **Opus Lemma A2 (Monomial Count Bounds)**: For `ℓ(D) := #{(n, a, b) : n*N + wt(a, b) ≤ D}`
and `W₀ := max wt(a, b)`, we have `D - W₀ ≤ ℓ(D) ≤ D + 1`. -/
theorem langWeight_count_bounds {q m : ℕ} (hq : 2 ≤ q) (D : ℕ) :
    let N := (q - 1) * q ^ m
    let W₀ := Finset.univ.sup (fun p : Fin (q - 1) × (Fin m → Fin q) => langBasisWeight q m p.1 p.2)
    let ell := ((Finset.range (D + 1) ×ˢ Finset.univ).filter
      (fun t : ℕ × (Fin (q - 1) × (Fin m → Fin q)) =>
        N * t.1 + langBasisWeight q m t.2.1 t.2.2 ≤ D)).card
    D - W₀ ≤ ell ∧ ell ≤ D + 1 := by
  classical
  let N := (q - 1) * q ^ m
  let W₀ := Finset.univ.sup (fun p : Fin (q - 1) × (Fin m → Fin q) => langBasisWeight q m p.1 p.2)
  have hN : 0 < N := mul_pos (by omega) (pow_pos (by omega) m)
  let S := (Finset.range (D + 1) ×ˢ Finset.univ).filter
    (fun t : ℕ × (Fin (q - 1) × (Fin m → Fin q)) =>
      N * t.1 + langBasisWeight q m t.2.1 t.2.2 ≤ D)
  let ell := S.card
  change D - W₀ ≤ ell ∧ ell ≤ D + 1
  let ω : ℕ × (Fin (q - 1) × (Fin m → Fin q)) → ℕ :=
    fun t => N * t.1 + langBasisWeight q m t.2.1 t.2.2
  have hω_inj : Function.Injective ω := by
    rintro ⟨n₁, a₁, b₁⟩ ⟨n₂, a₂, b₂⟩ h
    have hmod : langBasisWeight q m a₁ b₁ ≡ langBasisWeight q m a₂ b₂ [MOD N] := by
      have h1 : N * n₁ + langBasisWeight q m a₁ b₁ ≡ langBasisWeight q m a₁ b₁ [MOD N] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right N n₁)).add_right _
      have h2 : N * n₂ + langBasisWeight q m a₂ b₂ ≡ langBasisWeight q m a₂ b₂ [MOD N] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right N n₂)).add_right _
      exact h1.symm.trans ((congrArg (· % N) h).trans h2)
    obtain ⟨rfl, rfl⟩ := (langBasisWeight_modEq_iff hq a₁ a₂ b₁ b₂).mp hmod
    have hn : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hN (Nat.add_right_cancel h)
    subst hn; rfl
  have hell_upper : ell ≤ D + 1 := by
    have himg : S.card ≤ (Finset.range (D + 1)).card := by
      refine Finset.card_le_card_of_injOn ω ?_ (fun x _ y _ h => hω_inj h)
      intro t ht
      change ω t ∈ Finset.range (D + 1)
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2
    simpa [ell, S] using himg
  have hell_lower : D - W₀ ≤ ell := by
    by_cases hDW : D < W₀
    · simpa only [Nat.sub_eq_zero_of_le hDW.le] using (Nat.zero_le ell)
    · have hWD : W₀ ≤ D := le_of_not_gt hDW
      have hcard_icc : (Finset.Icc W₀ D).card = D + 1 - W₀ := by simp
      have hsurj : ∀ x ∈ Finset.Icc W₀ D, ∃ t ∈ S, ω t = x := by
        intro x hx
        rw [Finset.mem_Icc] at hx
        obtain ⟨a, b, hmod⟩ := langBasisWeight_mod_surj hq x
        have hw_le : langBasisWeight q m a b ≤ W₀ :=
          Finset.le_sup (f := fun p => langBasisWeight q m p.1 p.2) (Finset.mem_univ (a, b))
        have hx_ge : langBasisWeight q m a b ≤ x := hw_le.trans hx.1
        have hdvd : N ∣ x - langBasisWeight q m a b := by
          have hdvdZ : (N : ℤ) ∣ (x : ℤ) - (langBasisWeight q m a b : ℤ) :=
            Nat.modEq_iff_dvd.mp hmod
          rw [← Int.natCast_dvd_natCast]
          simpa [Int.ofNat_sub hx_ge] using hdvdZ
        let n := (x - langBasisWeight q m a b) / N
        have hω_eq : ω ⟨n, a, b⟩ = x := by
          dsimp [ω, n]
          rw [Nat.mul_div_cancel' hdvd]
          omega
        have hn_le : n ≤ D := by
          have : n ≤ N * n := Nat.le_mul_of_pos_left n hN
          have hw : N * n ≤ ω (n, a, b) := by dsimp [ω]; omega
          have hnx : n ≤ x := this.trans (hw.trans hω_eq.le)
          exact hnx.trans hx.2
        refine ⟨⟨n, a, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), Finset.mem_univ _⟩, ?_⟩, hω_eq⟩
        change ω (n, a, b) ≤ D
        exact hω_eq.le.trans hx.2
      have hle : (Finset.Icc W₀ D).card ≤ S.card :=
        Finset.card_le_card_of_surjOn ω (fun x hx => by
          obtain ⟨t, ht, htx⟩ := hsurj x hx
          exact ⟨t, ht, htx⟩)
      rw [hcard_icc] at hle
      change D + 1 - W₀ ≤ ell at hle
      omega
  exact ⟨hell_lower, hell_upper⟩


#print axioms langWeight_count_bounds

end BinaryPrimeSums.LangTorsor
