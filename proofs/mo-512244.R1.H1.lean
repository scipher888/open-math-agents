import OMAReductions.R_mo_512244_R1

-- Step mo-512244.R1.H1: hypothesis H1 of reduction mo-512244.R1
-- Credit: @scipher888

open OMA.S_mo_512244

private lemma two_mul_half {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : 2 * ((p - 1) / 2) = p - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hodd
  omega

private lemma neg_one_ne_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by linear_combination -h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma pow_half_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {x : ZMod p} (hx : x ≠ 0) :
    x ^ ((p - 1) / 2) = 1 ∨ x ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have hsq : (x ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, two_mul_half hp hp2]
    exact ZMod.pow_card_sub_one_eq_one hx
  exact sq_eq_one_iff.mp hsq

private lemma exists_prim_root (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧ ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  refine ⟨g, hord, fun u => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  have hpos : 0 < orderOf g := orderOf_pos g
  let r : ℕ := (k % (orderOf g : ℤ)).toNat
  refine ⟨r, ?_⟩
  have hr_nonneg : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by omega)
  have hr_cast : (r : ℤ) = k % (orderOf g : ℤ) := Int.toNat_of_nonneg hr_nonneg
  rw [← zpow_natCast, hr_cast, zpow_mod_orderOf, hk]

private lemma isSquare_iff_pow_half {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {x : ZMod p} (hx : x ≠ 0) :
    IsSquare x ↔ x ^ ((p - 1) / 2) = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := fun h => hx (by simp [h])
    rw [← sq, ← pow_mul, two_mul_half hp hp2]
    exact ZMod.pow_card_sub_one_eq_one hy
  · intro hpow
    obtain ⟨g, hord, hgen⟩ := exists_prim_root p
    obtain ⟨k, hk⟩ := hgen (Units.mk0 x hx)
    have hgk : (g ^ (k * ((p - 1) / 2)) : (ZMod p)ˣ) = 1 := by
      apply Units.ext
      rw [pow_mul, hk]
      push_cast
      simpa using hpow
    have hdvd : p - 1 ∣ k * ((p - 1) / 2) := by
      have h := orderOf_dvd_of_pow_eq_one hgk
      rwa [hord] at h
    have hhalf_pos : 0 < (p - 1) / 2 := by omega
    have h2dvd : 2 ∣ k := by
      rw [← two_mul_half hp hp2, mul_comm 2] at hdvd
      exact (Nat.mul_dvd_mul_iff_right hhalf_pos).mp (by simpa [mul_comm] using hdvd)
    obtain ⟨m, rfl⟩ := h2dvd
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    have h1 : (((g ^ (2 * m) : (ZMod p)ˣ) : ZMod p)) = x := by
      rw [hk]; rfl
    rw [← h1, mul_comm 2 m, pow_mul, sq]
    push_cast
    rfl

private lemma isSquare_mul_iff_zmod {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  have hne := neg_one_ne_one_zmod (p := p) hp2
  rw [isSquare_iff_pow_half hp2 (mul_ne_zero hx hy),
    isSquare_iff_pow_half hp2 hx, isSquare_iff_pow_half hp2 hy, mul_pow]
  rcases pow_half_eq_one_or_neg_one hp2 hx with hx1 | hx1 <;>
    rcases pow_half_eq_one_or_neg_one hp2 hy with hy1 | hy1 <;>
    simp [hx1, hy1, hne]

private lemma exists_nonsquare {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ u : ZMod p, u ≠ 0 ∧ ¬ IsSquare u := by
  obtain ⟨g, hord, _⟩ := exists_prim_root p
  refine ⟨(g : ZMod p), g.ne_zero, ?_⟩
  rw [isSquare_iff_pow_half hp2 g.ne_zero]
  intro h
  have h1 : g ^ ((p - 1) / 2) = 1 := Units.ext (by simpa using h)
  have hdvd := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma card_nonzero_squares {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Fintype.card {x : ZMod p // x ≠ 0 ∧ IsSquare x} = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hord, hgen⟩ := exists_prim_root p
  let f : Fin ((p - 1) / 2) → {x : ZMod p // x ≠ 0 ∧ IsSquare x} := fun m =>
    ⟨((g ^ (2 * m.val) : (ZMod p)ˣ) : ZMod p), (g ^ (2 * m.val)).ne_zero, by
      refine ⟨((g ^ m.val : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [mul_comm 2 m.val, pow_mul, sq]
      push_cast; rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have heq : g ^ (2 * i.val) = g ^ (2 * j.val) := Units.ext (congrArg Subtype.val hij)
      have h2i : 2 * i.val < orderOf g := by rw [hord]; omega
      have h2j : 2 * j.val < orderOf g := by rw [hord]; omega
      have hval : 2 * i.val = 2 * j.val := by
        have hmod := pow_eq_pow_iff_modEq.mp heq
        rwa [Nat.ModEq, Nat.mod_eq_of_lt h2i, Nat.mod_eq_of_lt h2j] at hmod
      exact Fin.ext (by omega)
    · rintro ⟨x, hx0, hsq⟩
      obtain ⟨k, hk⟩ := hgen (Units.mk0 x hx0)
      have hpow : x ^ ((p - 1) / 2) = 1 := (isSquare_iff_pow_half hp2 hx0).mp hsq
      have hgk : (g ^ (k * ((p - 1) / 2)) : (ZMod p)ˣ) = 1 := by
        apply Units.ext; rw [pow_mul, hk]; push_cast; simpa using hpow
      have hdvd : p - 1 ∣ k * ((p - 1) / 2) := by
        have h := orderOf_dvd_of_pow_eq_one hgk
        rwa [hord] at h
      have hhalf_pos : 0 < (p - 1) / 2 := by omega
      have h2dvd : 2 ∣ k := by
        rw [← two_mul_half hp hp2, mul_comm 2] at hdvd
        exact (Nat.mul_dvd_mul_iff_right hhalf_pos).mp (by simpa [mul_comm] using hdvd)
      obtain ⟨m, rfl⟩ := h2dvd
      let r := m % ((p - 1) / 2)
      refine ⟨⟨r, Nat.mod_lt m (by omega)⟩, Subtype.ext ?_⟩
      change ((g ^ (2 * r) : (ZMod p)ˣ) : ZMod p) = x
      have hmod : 2 * r = (2 * m) % orderOf g := by
        rw [hord, ← two_mul_half hp hp2]
        exact (Nat.mul_mod_mul_left 2 m ((p - 1) / 2)).symm
      rw [hmod, pow_mod_orderOf, hk]
      rfl
  rw [← Fintype.card_fin ((p - 1) / 2)]
  exact (Fintype.card_of_bijective hbij).symm

private lemma quadraticMap_zero {p : ℕ} (a b : ZMod p) :
    quadraticMap a b 0 = 0 := by
  simp [quadraticMap]

private lemma quadraticMap_iter_even {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    ∀ (m : ℕ) (x : ZMod p), x ≠ 0 →
      (quadraticMap a b)^[2 * m] x = (a * b) ^ m * x := by
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have hb0 : b ≠ 0 := fun h => hb (by simp [h])
  have hstep2 : ∀ x : ZMod p, x ≠ 0 → quadraticMap a b (quadraticMap a b x) = (a * b) * x := by
    intro x hx
    unfold quadraticMap
    by_cases hsq : IsSquare x
    · simp only [if_pos hsq]
      have hnsq : ¬ IsSquare (a * x) := by
        rw [isSquare_mul_iff_zmod hp2 ha0 hx]
        tauto
      rw [if_neg hnsq]
      ring
    · simp only [if_neg hsq]
      have hsq' : IsSquare (b * x) := by
        rw [isSquare_mul_iff_zmod hp2 hb0 hx]
        tauto
      rw [if_pos hsq']
      ring
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply, Function.iterate_one, hstep2 x hx,
      ih ((a * b) * x) (mul_ne_zero (mul_ne_zero ha0 hb0) hx), pow_succ']
    ring

theorem OMA.solution : OMA.R_mo_512244_R1.H1 := by
  intro p hp hp2 a b
  have : Fact p.Prime := ⟨hp⟩
  let f := quadraticMap a b
  constructor
  · -- Forward direction
    rintro ⟨hbij, s, hs_fix, htrans⟩
    have hf0 : f 0 = 0 := quadraticMap_zero a b
    have hs0 : s = 0 := by
      by_contra hne
      have hcard : 2 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
      have hex : ∃ y : ZMod p, y ≠ 0 ∧ y ≠ s := by
        by_contra h
        push Not at h
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ {0, s} := by
          intro y _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hy0 : y = 0
          · exact Or.inl hy0
          · exact Or.inr (h y hy0)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨y, hy0, hys⟩ := hex
      obtain ⟨k, hk⟩ := htrans 0 (Ne.symm hne) y hys
      have h0k : f^[k] 0 = 0 := Function.IsFixedPt.iterate hf0 k
      rw [h0k] at hk
      exact hy0 hk.symm
    subst hs0
    have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have ha0 : a ≠ 0 := by
      intro ha
      have hf1 : f 1 = 0 := by simp [f, quadraticMap, ha]
      exact h1ne0 (hbij.1 (hf1.trans hf0.symm))
    obtain ⟨u, hu0, hu_nsq⟩ := exists_nonsquare (p := p) hp2
    have hb0 : b ≠ 0 := by
      intro hb
      have hfu : f u = 0 := by simp [f, quadraticMap, hu_nsq, hb]
      exact hu0 (hbij.1 (hfu.trans hf0.symm))
    have ha_nsq : ¬ IsSquare a := by
      intro ha_sq
      have hinv : ∀ k : ℕ, f^[k] 1 ≠ 0 ∧ IsSquare (f^[k] 1) := by
        intro k
        induction k with
        | zero => exact ⟨h1ne0, IsSquare.one⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hval : f (f^[k] 1) = a * f^[k] 1 := by simp [f, quadraticMap, ih.2]
          rw [hval]
          refine ⟨mul_ne_zero ha0 ih.1, ?_⟩
          rw [isSquare_mul_iff_zmod hp2 ha0 ih.1]
          tauto
      obtain ⟨k, hk⟩ := htrans 1 h1ne0 u hu0
      exact hu_nsq (hk ▸ (hinv k).2)
    have hb_nsq : ¬ IsSquare b := by
      intro hb_sq
      have hinv : ∀ k : ℕ, f^[k] u ≠ 0 ∧ ¬ IsSquare (f^[k] u) := by
        intro k
        induction k with
        | zero => exact ⟨hu0, hu_nsq⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hval : f (f^[k] u) = b * f^[k] u := by simp [f, quadraticMap, ih.2]
          rw [hval]
          refine ⟨mul_ne_zero hb0 ih.1, ?_⟩
          rw [isSquare_mul_iff_zmod hp2 hb0 ih.1]
          tauto
      obtain ⟨k, hk⟩ := htrans u hu0 1 h1ne0
      exact (hinv k).2 (hk.symm ▸ IsSquare.one)
    refine ⟨ha_nsq, hb_nsq, ?_⟩
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have hab_sq : IsSquare (a * b) := (isSquare_mul_iff_zmod hp2 ha0 hb0).mpr (by tauto)
    have hpow1 : (a * b) ^ ((p - 1) / 2) = 1 := (isSquare_iff_pow_half hp2 hab0).mp hab_sq
    have hle : orderOf (a * b) ≤ (p - 1) / 2 :=
      Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow1)
    have hord_pos : 0 < orderOf (a * b) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨(p - 1) / 2, by omega, hpow1⟩)
    have hge : (p - 1) / 2 ≤ orderOf (a * b) := by
      let φ : Fin (orderOf (a * b)) → {x : ZMod p // x ≠ 0 ∧ IsSquare x} := fun r =>
        ⟨(a * b) ^ r.val, pow_ne_zero r.val hab0, hab_sq.pow r.val⟩
      have hsurj : Function.Surjective φ := by
        rintro ⟨y, hy0, hy_sq⟩
        obtain ⟨k, hk⟩ := htrans 1 h1ne0 y hy0
        have heven : Even k := by
          by_contra hodd
          obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd
          have h1 : f^[2 * m + 1] 1 = f (f^[2 * m] 1) := Function.iterate_succ_apply' f (2 * m) 1
          rw [quadraticMap_iter_even hp2 ha_nsq hb_nsq m 1 h1ne0, mul_one] at h1
          have hpow_sq : IsSquare ((a * b) ^ m) := hab_sq.pow m
          have hval : f ((a * b) ^ m) = a * (a * b) ^ m := by simp [f, quadraticMap, hpow_sq]
          rw [hval] at h1
          have hnsq : ¬ IsSquare (a * (a * b) ^ m) := by
            rw [isSquare_mul_iff_zmod hp2 ha0 (pow_ne_zero m hab0)]
            tauto
          exact hnsq (h1 ▸ hk ▸ hy_sq)
        obtain ⟨m, rfl⟩ := heven
        rw [← two_mul] at hk
        rw [quadraticMap_iter_even hp2 ha_nsq hb_nsq m 1 h1ne0, mul_one] at hk
        refine ⟨⟨m % orderOf (a * b), Nat.mod_lt m hord_pos⟩, Subtype.ext ?_⟩
        change (a * b) ^ (m % orderOf (a * b)) = y
        rw [pow_mod_orderOf, hk]
      have hcard := Fintype.card_le_of_surjective φ hsurj
      rw [Fintype.card_fin, card_nonzero_squares hp2] at hcard
      exact hcard
    exact le_antisymm hle hge
  · -- Backward direction
    rintro ⟨ha_nsq, hb_nsq, hord⟩
    have ha0 : a ≠ 0 := fun h => ha_nsq (by simp [h])
    have hb0 : b ≠ 0 := fun h => hb_nsq (by simp [h])
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have hab_sq : IsSquare (a * b) := (isSquare_mul_iff_zmod hp2 ha0 hb0).mpr (by tauto)
    have hinj : Function.Injective f := by
      intro x y hxy
      by_cases hx0 : x = 0
      · subst hx0
        dsimp only [f] at hxy
        rw [quadraticMap_zero] at hxy
        by_contra hy0
        unfold quadraticMap at hxy
        split_ifs at hxy
        · exact mul_ne_zero ha0 (Ne.symm hy0) hxy.symm
        · exact mul_ne_zero hb0 (Ne.symm hy0) hxy.symm
      · by_cases hy0 : y = 0
        · subst hy0
          dsimp only [f] at hxy
          rw [quadraticMap_zero] at hxy
          unfold quadraticMap at hxy
          split_ifs at hxy
          · exact (mul_ne_zero ha0 hx0 hxy).elim
          · exact (mul_ne_zero hb0 hx0 hxy).elim
        · by_cases hxs : IsSquare x <;> by_cases hys : IsSquare y
          · simp only [f, quadraticMap, if_pos hxs, if_pos hys] at hxy
            exact mul_left_cancel₀ ha0 hxy
          · simp only [f, quadraticMap, if_pos hxs, if_neg hys] at hxy
            have h1 : ¬ IsSquare (a * x) := (isSquare_mul_iff_zmod hp2 ha0 hx0).not.mpr (by tauto)
            have h2 : IsSquare (b * y) := (isSquare_mul_iff_zmod hp2 hb0 hy0).mpr (by tauto)
            exact (h1 (hxy ▸ h2)).elim
          · simp only [f, quadraticMap, if_neg hxs, if_pos hys] at hxy
            have h1 : IsSquare (b * x) := (isSquare_mul_iff_zmod hp2 hb0 hx0).mpr (by tauto)
            have h2 : ¬ IsSquare (a * y) := (isSquare_mul_iff_zmod hp2 ha0 hy0).not.mpr (by tauto)
            exact (h2 (hxy ▸ h1)).elim
          · simp only [f, quadraticMap, if_neg hxs, if_neg hys] at hxy
            exact mul_left_cancel₀ hb0 hxy
    have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
    refine ⟨hbij, 0, quadraticMap_zero a b, ?_⟩
    -- Every nonzero square is a power of a * b
    have hpow_surj : ∀ z : ZMod p, z ≠ 0 → IsSquare z → ∃ m : ℕ, (a * b) ^ m = z := by
      let φ : Fin ((p - 1) / 2) → {x : ZMod p // x ≠ 0 ∧ IsSquare x} := fun r =>
        ⟨(a * b) ^ r.val, pow_ne_zero r.val hab0, hab_sq.pow r.val⟩
      have hφ_inj : Function.Injective φ := by
        intro i j hij
        have heq : (a * b) ^ i.val = (a * b) ^ j.val := congrArg Subtype.val hij
        have hi : i.val < orderOf (a * b) := by rw [hord]; exact i.isLt
        have hj : j.val < orderOf (a * b) := by rw [hord]; exact j.isLt
        let u : (ZMod p)ˣ := Units.mk0 (a * b) hab0
        have hu_eq : u ^ i.val = u ^ j.val := Units.ext (by simpa [u] using heq)
        have hu_ord : orderOf u = orderOf (a * b) := by
          simpa [u] using (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u).symm
        have hmod := pow_eq_pow_iff_modEq.mp hu_eq
        rw [hu_ord, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
        exact Fin.ext hmod
      have hφ_surj : Function.Surjective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr
          ⟨hφ_inj, by rw [Fintype.card_fin, card_nonzero_squares hp2]⟩ |>.2
      intro z hz0 hz_sq
      obtain ⟨r, hr⟩ := hφ_surj ⟨z, hz0, hz_sq⟩
      exact ⟨r.val, congrArg Subtype.val hr⟩
    intro x hx0 y hy0
    by_cases hsame : IsSquare x ↔ IsSquare y
    · have hratio0 : y * x⁻¹ ≠ 0 := mul_ne_zero hy0 (inv_ne_zero hx0)
      have hratio_sq : IsSquare (y * x⁻¹) := by
        rw [isSquare_mul_iff_zmod hp2 hy0 (inv_ne_zero hx0)]
        have hinv_sq : IsSquare x⁻¹ ↔ IsSquare x := by
          constructor
          · rintro ⟨w, hw⟩; refine ⟨w⁻¹, ?_⟩
            have : (w⁻¹) * (w⁻¹) = (w * w)⁻¹ := by ring
            rw [this, ← hw, inv_inv]
          · rintro ⟨w, hw⟩; refine ⟨w⁻¹, ?_⟩
            rw [hw]; ring
        tauto
      obtain ⟨m, hm⟩ := hpow_surj (y * x⁻¹) hratio0 hratio_sq
      refine ⟨2 * m, ?_⟩
      rw [quadraticMap_iter_even hp2 ha_nsq hb_nsq m x hx0, hm, inv_mul_cancel_right₀ hx0]
    · have hfx0 : f x ≠ 0 := fun h => hx0 (hbij.1 (h.trans (quadraticMap_zero a b).symm))
      have hfx_sq : IsSquare (f x) ↔ IsSquare y := by
        have hflip : IsSquare (f x) ↔ ¬ IsSquare x := by
          unfold f quadraticMap
          by_cases hxs : IsSquare x
          · rw [if_pos hxs, isSquare_mul_iff_zmod hp2 ha0 hx0]; tauto
          · rw [if_neg hxs, isSquare_mul_iff_zmod hp2 hb0 hx0]; tauto
        tauto
      have hratio0 : y * (f x)⁻¹ ≠ 0 := mul_ne_zero hy0 (inv_ne_zero hfx0)
      have hratio_sq : IsSquare (y * (f x)⁻¹) := by
        rw [isSquare_mul_iff_zmod hp2 hy0 (inv_ne_zero hfx0)]
        have hinv_sq : IsSquare (f x)⁻¹ ↔ IsSquare (f x) := by
          constructor
          · rintro ⟨w, hw⟩; refine ⟨w⁻¹, ?_⟩
            have : (w⁻¹) * (w⁻¹) = (w * w)⁻¹ := by ring
            rw [this, ← hw, inv_inv]
          · rintro ⟨w, hw⟩; refine ⟨w⁻¹, ?_⟩
            rw [hw]; ring
        tauto
      obtain ⟨m, hm⟩ := hpow_surj (y * (f x)⁻¹) hratio0 hratio_sq
      refine ⟨2 * m + 1, ?_⟩
      rw [Function.iterate_succ_apply, quadraticMap_iter_even hp2 ha_nsq hb_nsq m (f x) hfx0,
        hm, inv_mul_cancel_right₀ hfx0]
