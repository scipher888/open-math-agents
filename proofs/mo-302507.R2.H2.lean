import OMAReductions.R_mo_302507_R2

-- Step mo-302507.R2.H2: hypothesis H2 of reduction mo-302507.R2 (Legendre's Three-Square Theorem)
-- Credit: @scipher888
-- Adapted from merged upstream proofs/oeis-a391613.lean (lines 354-1040, Apache-2.0)

section
open MeasureTheory
open scoped Matrix

namespace OeisA391613.S2

/-! ### Section 2: Minkowski Determinant-1 Lemma -/

private lemma exists_unit_vec_det1 (G : Matrix (Fin 3) (Fin 3) ℤ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hMG : Mᵀ * M = G.map (Int.cast : ℤ → ℝ))
    (hMdet : |M.det| = 1) :
    ∃ v : Fin 3 → ℤ, v ⬝ᵥ G.mulVec v = 1 := by
  have hMdet_ne : M.det ≠ 0 := by intro h; rw [h, abs_zero] at hMdet; norm_num at hMdet
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_ne
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  let fM : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap M.toLin' M⁻¹.toLin'
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M hMunit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M hMunit, Matrix.toLin'_one])
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.trans (fM.trans e.symm)
  let b₀ : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b₀.map T
  have hb_apply : ∀ i : Fin 3, ∀ j : Fin 3, (b i) j = M j i := by
    intro i j
    simp [b, b₀, T, fM, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hdet_b : b₀.det b = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext j i
    rw [Module.Basis.toMatrix_apply]
    simpa [b₀] using hb_apply i j
  have hvol_b₀ : volume (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume)]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
  have hvol_b : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.measure_fundamentalDomain b volume b₀, hdet_b, hMdet, hvol_b₀, ENNReal.ofReal_one,
      mul_one]
  let L : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hFD : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (Real.sqrt 2)
  have hsym : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Metric.mem_ball, dist_zero_right, norm_neg] at hx ⊢
    exact hx
  have hconv : Convex ℝ s := convex_ball 0 (Real.sqrt 2)
  have hvol_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      volume s := by
    rw [hvol_b, one_mul, finrank_euclideanSpace_fin]
    simp only [s, EuclideanSpace.volume_ball_fin_three]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq3 : (2 : ℝ) < Real.sqrt 2 ^ 3 := by
      have : Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      linarith
    nlinarith
  have : Countable L := by
    have : Countable (Submodule.span ℤ (Set.range b)) := by
      let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun c => ∑ i, c i • b i
      have hsurj : ∀ x ∈ Submodule.span ℤ (Set.range b), ∃ c : Fin 3 → ℤ, f c = x := by
        intro x hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      exact Set.countable_coe_iff.mpr ((Set.countable_range f).mono fun x hx => hsurj x hx)
    exact this
  obtain ⟨⟨x, hxL⟩, hxne, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hFD hsym hconv hvol_lt
  have hxne' : x ≠ 0 := by intro h; exact hxne (Subtype.ext h)
  have hxspan : x ∈ Submodule.span ℤ (Set.range b) := hxL
  rw [Submodule.mem_span_range_iff_exists_fun] at hxspan
  rcases hxspan with ⟨v, hv⟩
  have hnorm_sq_lt : ‖x‖ ^ 2 < 2 := by
    simp only [s, Metric.mem_ball, dist_zero_right] at hxs
    have h1 : ‖x‖ ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hnorm_sq_pos : 0 < ‖x‖ ^ 2 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hxne'
    positivity
  have hxj : ∀ j : Fin 3, x j = (M.mulVec (fun i => (v i : ℝ))) j := by
    intro j
    rw [← hv]
    have hsum : (∑ i : Fin 3, v i • b i).ofLp j = ∑ i : Fin 3, (v i : ℝ) * (b i).ofLp j := by
      simp [Fin.sum_univ_three]
    rw [hsum]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_apply i j]
    ring
  have hnorm_eq : ‖x‖ ^ 2 = ((v ⬝ᵥ G.mulVec v : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hxj]
    have h1 : ∑ j : Fin 3, M.mulVec (fun i => (v i : ℝ)) j ^ 2 =
        (fun i => (v i : ℝ)) ⬝ᵥ (Mᵀ * M).mulVec (fun i => (v i : ℝ)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [h1, hMG]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hlt2 : (v ⬝ᵥ G.mulVec v : ℤ) < 2 := by exact_mod_cast (hnorm_eq ▸ hnorm_sq_lt)
  have hgt0 : (0 : ℤ) < v ⬝ᵥ G.mulVec v := by exact_mod_cast (hnorm_eq ▸ hnorm_sq_pos)
  exact ⟨v, by omega⟩

private lemma complete_unit_vec_SL3 (v u : Fin 3 → ℤ) (hvu : v ⬝ᵥ u = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.col 0 = v ∧ P.col 1 ⬝ᵥ u = 0 ∧ P.col 2 ⬝ᵥ u = 0 ∧ P.det = 1 := by
  have hvu' : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hvu
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · rcases h01 with ⟨hu0, hu1⟩
    let P : Matrix (Fin 3) (Fin 3) ℤ := !![v 0, 1, 0; v 1, 0, u 2; v 2, 0, 0]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> rfl
    · simp [P, Matrix.col, dotProduct, Fin.sum_univ_three, hu0, hu1]
    · simp [P, Matrix.col, dotProduct, Fin.sum_univ_three, hu0, hu1]
    · simp [P, Matrix.det_fin_three]
      rw [hu0, hu1] at hvu'
      linarith
  · let g : ℤ := (Int.gcd (u 0) (u 1) : ℤ)
    have hgpos : g ≠ 0 := by
      simp only [g, ne_eq, Int.natCast_eq_zero, Int.gcd_eq_zero_iff]
      exact h01
    have hgd0 : g ∣ u 0 := Int.gcd_dvd_left (u 0) (u 1)
    have hgd1 : g ∣ u 1 := Int.gcd_dvd_right (u 0) (u 1)
    rcases hgd0 with ⟨a, ha⟩
    rcases hgd1 with ⟨b, hb⟩
    have hbez : g = u 0 * Int.gcdA (u 0) (u 1) + u 1 * Int.gcdB (u 0) (u 1) :=
      Int.gcd_eq_gcd_ab (u 0) (u 1)
    let c : ℤ := Int.gcdA (u 0) (u 1)
    let d : ℤ := Int.gcdB (u 0) (u 1)
    have habcd : a * c + b * d = 1 := by
      have : g * (a * c + b * d) = g * 1 := by
        calc g * (a * c + b * d) = (g * a) * c + (g * b) * d := by ring
          _ = u 0 * c + u 1 * d := by rw [← ha, ← hb]
          _ = g := hbez.symm
          _ = g * 1 := by ring
      exact mul_left_cancel₀ hgpos this
    let P : Matrix (Fin 3) (Fin 3) ℤ := !![v 0, -b, -u 2 * c; v 1, a, -u 2 * d; v 2, 0, g]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> rfl
    · simp only [P, Matrix.col, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [ha, hb]; ring
    · simp only [P, Matrix.col, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [ha, hb]
      calc -u 2 * c * (g * a) + -u 2 * d * (g * b) + g * u 2
          = g * u 2 * (1 - (a * c + b * d)) := by ring
        _ = 0 := by rw [habcd]; ring
    · simp only [P, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : v 0 * a * g - v 0 * (-u 2 * d) * 0 - -b * v 1 * g + -b * (-u 2 * d) * v 2 +
          -u 2 * c * v 1 * 0 - -u 2 * c * a * v 2
          = v 0 * (g * a) + v 1 * (g * b) + v 2 * u 2 * (a * c + b * d) := by ring
      rw [this, ← ha, ← hb, habcd]
      linarith

private lemma reduce_pos_def_det1_2x2 :
    ∀ s : ℕ, ∀ A B C : ℤ, 0 < A → 0 < C → A * C - B ^ 2 = 1 → (A + C).toNat = s →
      ∃ Q : Matrix (Fin 2) (Fin 2) ℤ,
        Q.det = 1 ∧ Qᵀ * !![A, B; B, C] * Q = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro A B C hA hC hdet hs
    by_cases hA1 : A = 1
    · subst hA1
      have hCeq : C = B ^ 2 + 1 := by linarith
      refine ⟨!![1, -B; 0, 1], by simp [Matrix.det_fin_two], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, hCeq]; try ring)
    by_cases hC1 : C = 1
    · subst hC1
      have hAeq : A = B ^ 2 + 1 := by linarith
      refine ⟨!![0, -1; 1, B], by simp [Matrix.det_fin_two], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, hAeq]; try ring)
    have hA2 : 2 ≤ A := by omega
    have hC2 : 2 ≤ C := by omega
    -- Either 2*|B| > A or 2*|B| > C
    have hgt : A < 2 * |B| ∨ C < 2 * |B| := by
      by_contra h
      push Not at h
      have h1 : 4 * B ^ 2 ≤ A * C := by
        have hB2 : (2 * |B|) ^ 2 = 4 * B ^ 2 := by rw [mul_pow, sq_abs]; ring
        nlinarith [abs_nonneg B]
      nlinarith
    rcases hgt with hBA | hBC
    · -- Reduce C using sign of B: e2' = e2 - sgn(B) * e1
      let eps : ℤ := if 0 ≤ B then 1 else -1
      have heps2 : eps ^ 2 = 1 := by dsimp [eps]; split_ifs <;> norm_num
      have hepsB : eps * B = |B| := by
        dsimp [eps]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      let B' : ℤ := B - eps * A
      let C' : ℤ := A + C - 2 * |B|
      have hdet' : A * C' - B' ^ 2 = 1 := by
        dsimp [B', C']
        have hcalc : A * (A + C - 2 * |B|) - (B - eps * A) ^ 2 =
            A * C - B ^ 2 + (1 - eps ^ 2) * A ^ 2 + 2 * A * (eps * B - |B|) := by ring
        rw [hcalc, hdet, heps2, hepsB]; ring
      have hC'pos : 0 < C' := by nlinarith [sq_nonneg B']
      have hs' : (A + C').toNat < s := by omega
      obtain ⟨Q', hQ'det, hQ'eq⟩ := ih (A + C').toNat hs' A B' C' hA hC'pos hdet' rfl
      let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -eps; 0, 1]
      have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
      have hSHS : Sᵀ * !![A, B; B, C] * S = !![A, B'; B', C'] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S, B', C', Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [heps2, hepsB]
      refine ⟨S * Q', by rw [Matrix.det_mul, hSdet, hQ'det, one_mul], ?_⟩
      calc (S * Q')ᵀ * !![A, B; B, C] * (S * Q')
          = Q'ᵀ * (Sᵀ * !![A, B; B, C] * S) * Q' := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Q'ᵀ * !![A, B'; B', C'] * Q' := by rw [hSHS]
        _ = 1 := hQ'eq
    · -- Reduce A using sign of B: e1' = e1 - sgn(B) * e2
      let eps : ℤ := if 0 ≤ B then 1 else -1
      have heps2 : eps ^ 2 = 1 := by dsimp [eps]; split_ifs <;> norm_num
      have hepsB : eps * B = |B| := by
        dsimp [eps]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      let B' : ℤ := B - eps * C
      let A' : ℤ := A + C - 2 * |B|
      have hdet' : A' * C - B' ^ 2 = 1 := by
        dsimp [B', A']
        have hcalc : (A + C - 2 * |B|) * C - (B - eps * C) ^ 2 =
            A * C - B ^ 2 + (1 - eps ^ 2) * C ^ 2 + 2 * C * (eps * B - |B|) := by ring
        rw [hcalc, hdet, heps2, hepsB]; ring
      have hA'pos : 0 < A' := by nlinarith [sq_nonneg B']
      have hs' : (A' + C).toNat < s := by omega
      obtain ⟨Q', hQ'det, hQ'eq⟩ := ih (A' + C).toNat hs' A' B' C hA'pos hC hdet' rfl
      let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -eps, 1]
      have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
      have hSHS : Sᵀ * !![A, B; B, C] * S = !![A', B'; B', C] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S, A', B', Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [heps2, hepsB]
      refine ⟨S * Q', by rw [Matrix.det_mul, hSdet, hQ'det, one_mul], ?_⟩
      calc (S * Q')ᵀ * !![A, B; B, C] * (S * Q')
          = Q'ᵀ * (Sᵀ * !![A, B; B, C] * S) * Q' := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Q'ᵀ * !![A', B'; B', C] * Q' := by rw [hSHS]
        _ = 1 := hQ'eq

theorem det1_orthonormal_basis (G : Matrix (Fin 3) (Fin 3) ℤ) (hGsym : G.IsSymm)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hMG : Mᵀ * M = G.map (Int.cast : ℤ → ℝ))
    (hMdet : |M.det| = 1) :
    ∃ v1 v2 v3 : Fin 3 → ℤ,
      v1 ⬝ᵥ G.mulVec v1 = 1 ∧ v2 ⬝ᵥ G.mulVec v2 = 1 ∧ v3 ⬝ᵥ G.mulVec v3 = 1 ∧
      ∀ w : Fin 3 → ℤ,
        w ⬝ᵥ G.mulVec w =
          (v1 ⬝ᵥ G.mulVec w) ^ 2 + (v2 ⬝ᵥ G.mulVec w) ^ 2 + (v3 ⬝ᵥ G.mulVec w) ^ 2 := by
  obtain ⟨v1, hv1⟩ := exists_unit_vec_det1 G M hMG hMdet
  have hGdet : G.det = 1 := by
    have h1 : (G.det : ℝ) = (G.map (Int.cast : ℤ → ℝ)).det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) G)
    have h2 : (G.map (Int.cast : ℤ → ℝ)).det = M.det ^ 2 := by
      rw [← hMG, Matrix.det_mul, Matrix.det_transpose, sq]
    have h3 : M.det ^ 2 = 1 := by
      have : |M.det| ^ 2 = 1 := by rw [hMdet]; norm_num
      rwa [sq_abs] at this
    exact_mod_cast (h1.trans (h2.trans h3))
  have hGpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ G.mulVec x := by
    intro x hx
    have hMdet_ne : M.det ≠ 0 := by intro h; rw [h, abs_zero] at hMdet; norm_num at hMdet
    let xr : Fin 3 → ℝ := fun i => (x i : ℝ)
    have hxr_ne : xr ≠ 0 := by
      intro h; apply hx; ext i
      have hi : xr i = 0 := congrFun h i
      dsimp only [xr] at hi
      exact_mod_cast hi
    have hMx_ne : M.mulVec xr ≠ 0 := by
      intro h
      have : M⁻¹.mulVec (M.mulVec xr) = 0 := by rw [h, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet_ne),
        Matrix.one_mulVec] at this
      exact hxr_ne this
    have hpos_r : (0 : ℝ) < ∑ j : Fin 3, (M.mulVec xr j) ^ 2 := by
      obtain ⟨j, hj⟩ : ∃ j, M.mulVec xr j ≠ 0 := Function.ne_iff.mp hMx_ne
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    have heq_r : ∑ j : Fin 3, (M.mulVec xr j) ^ 2 = ((x ⬝ᵥ G.mulVec x : ℤ) : ℝ) := by
      have h1 : ∑ j : Fin 3, M.mulVec xr j ^ 2 = xr ⬝ᵥ (Mᵀ * M).mulVec xr := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [h1, hMG]
      simp [xr, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    exact_mod_cast (heq_r ▸ hpos_r)
  obtain ⟨P, hP0, hP1, hP2, hPdet⟩ := complete_unit_vec_SL3 v1 (G.mulVec v1) hv1
  let K : Matrix (Fin 3) (Fin 3) ℤ := Pᵀ * G * P
  have hKsym : K.IsSymm := by
    simp [K, Matrix.IsSymm, Matrix.transpose_mul, hGsym.eq, Matrix.mul_assoc]
  have hKdet : K.det = 1 := by
    simp [K, Matrix.det_mul, Matrix.det_transpose, hPdet, hGdet]
  have hK_entry : ∀ i j : Fin 3, K i j = P.col i ⬝ᵥ G.mulVec (P.col j) := by
    intro i j
    simp [K, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext a; congr 1; ext b; ring
  have hK00 : K 0 0 = 1 := by rw [hK_entry, hP0, hv1]
  have hK10 : K 1 0 = 0 := by rw [hK_entry, hP0, hP1]
  have hK20 : K 2 0 = 0 := by rw [hK_entry, hP0, hP2]
  have hK01 : K 0 1 = 0 := (hKsym.apply 1 0).trans hK10
  have hK02 : K 0 2 = 0 := (hKsym.apply 2 0).trans hK20
  let A : ℤ := K 1 1
  let B : ℤ := K 1 2
  let C : ℤ := K 2 2
  have hK21 : K 2 1 = B := (hKsym.apply 1 2).trans rfl
  have hAC_det : A * C - B ^ 2 = 1 := by
    have := hKdet
    rw [Matrix.det_fin_three, hK00, hK01, hK02, hK10, hK20, hK21] at this
    dsimp only [A, B, C]
    linarith
  have hPcol_ne : ∀ i : Fin 3, P.col i ≠ 0 := by
    intro i hi
    have : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i (fun r => congrFun hi r)
    omega
  have hApos : 0 < A := by rw [show A = K 1 1 from rfl, hK_entry]; exact hGpos _ (hPcol_ne 1)
  have hCpos : 0 < C := by rw [show C = K 2 2 from rfl, hK_entry]; exact hGpos _ (hPcol_ne 2)
  obtain ⟨Q, hQdet, hQeq⟩ := reduce_pos_def_det1_2x2 (A + C).toNat A B C hApos hCpos hAC_det rfl
  let Q3 : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
  let U : Matrix (Fin 3) (Fin 3) ℤ := P * Q3
  have hQ3det : Q3.det = 1 := by
    simp [Q3, Matrix.det_fin_three]
    have := hQdet; rw [Matrix.det_fin_two] at this; linarith
  have hUdet : U.det = 1 := by rw [Matrix.det_mul, hPdet, hQ3det, one_mul]
  have hUGU : Uᵀ * G * U = 1 := by
    have h1 : Uᵀ * G * U = Q3ᵀ * K * Q3 := by
      simp only [U, K, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    have hQ00 : (Qᵀ * !![A, B; B, C] * Q) 0 0 = 1 := by rw [hQeq]; rfl
    have hQ01 : (Qᵀ * !![A, B; B, C] * Q) 0 1 = 0 := by rw [hQeq]; rfl
    have hQ10 : (Qᵀ * !![A, B; B, C] * Q) 1 0 = 0 := by rw [hQeq]; rfl
    have hQ11 : (Qᵀ * !![A, B; B, C] * Q) 1 1 = 1 := by rw [hQeq]; rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hQ00 hQ01 hQ10 hQ11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q3, Matrix.mul_apply, Fin.sum_univ_three,
        hK00, hK01, hK02, hK10, hK20, hK21] <;>
      dsimp only [A, B, C] at hQ00 hQ01 hQ10 hQ11 ⊢ <;>
      linarith
  have hUGUt : G = (Uᵀ * G)ᵀ * (Uᵀ * G) := by
    have hUinv : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hUdet, one_smul]
    have hEq : Uᵀ * G = U.adjugate := by
      calc Uᵀ * G = (Uᵀ * G) * (U * U.adjugate) := by rw [hUinv, Matrix.mul_one]
        _ = ((Uᵀ * G) * U) * U.adjugate := by simp only [Matrix.mul_assoc]
        _ = U.adjugate := by rw [hUGU, Matrix.one_mul]
    have hinv : U * (Uᵀ * G) = 1 := by rw [hEq, hUinv]
    calc G = 1 * G := (Matrix.one_mul G).symm
      _ = (U * (Uᵀ * G))ᵀ * G := by rw [hinv, Matrix.transpose_one]
      _ = (Uᵀ * G)ᵀ * Uᵀ * G := by rw [Matrix.transpose_mul]
      _ = (Uᵀ * G)ᵀ * (Uᵀ * G) := by rw [Matrix.mul_assoc]
  have hU_entry : ∀ i : Fin 3, U.col i ⬝ᵥ G.mulVec (U.col i) = (Uᵀ * G * U) i i := by
    intro i
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext a; congr 1; ext b; ring
  refine ⟨U.col 0, U.col 1, U.col 2, ?_, ?_, ?_, ?_⟩
  · rw [hU_entry, hUGU]; rfl
  · rw [hU_entry, hUGU]; rfl
  · rw [hU_entry, hUGU]; rfl
  · intro w
    have h1 : w ⬝ᵥ G.mulVec w = ((Uᵀ * G).mulVec w) ⬝ᵥ ((Uᵀ * G).mulVec w) := by
      conv_lhs => rw [hUGUt]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]
    have hrow : ∀ i : Fin 3, ((Uᵀ * G).mulVec w) i = U.col i ⬝ᵥ G.mulVec w := by
      intro i
      rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.col, Fin.sum_univ_three]
    conv_lhs => rw [dotProduct, Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]
    ring

end OeisA391613.S2
end

section
open MeasureTheory
open scoped Matrix

namespace OeisA391613.S3

/-! ### Section 3: Legendre's Three-Square Theorem (via Ankeny's t=1 construction) -/

private lemma exists_sq_add_dvd_of_jacobi {m q : ℕ} (hq : q.Prime)
    (hJ : jacobiSym (-(m : ℤ)) q = 1) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + (m : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := ZMod.isSquare_of_jacobiSym_eq_one hJ
  rcases hsq with ⟨r, hr⟩
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  ring

private lemma coprime_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : b.Coprime n) :
    a.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb.gcd_eq_one

private lemma coprime_sub_one_self {m : ℕ} (hm : 1 ≤ m) : (m - 1).Coprime m := by
  have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (m - 1))
  rwa [show m - 1 + 1 = m by omega] at h

private lemma dvd_add_one_of_modEq_sub_one {q m : ℕ} (hm : 1 ≤ m) (h : q ≡ m - 1 [MOD m]) :
    m ∣ q + 1 := by
  have h1 : q + 1 ≡ m - 1 + 1 [MOD m] := h.add_right 1
  rw [show m - 1 + 1 = m by omega] at h1
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)

private lemma int_emod_eq_neg_one_of_dvd {a m : ℕ} (h : m ∣ a + 1) :
    (a : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rcases h with ⟨k, hk⟩
  exact Int.emod_eq_zero_of_dvd ⟨(k : ℤ), by omega⟩

private lemma ankeny_params {m : ℕ} (hm0 : 2 ≤ m) (hm4 : m % 4 ≠ 0) (hm8 : m % 8 ≠ 7) :
    ∃ (d : ℕ) (b c k : ℤ), 0 < d ∧ b ^ 2 + (m : ℤ) = c * (d : ℤ) ∧ (d : ℤ) + 1 = k * (m : ℤ) := by
  have hcases : m % 4 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 6 := by omega
  rcases hcases with hm1 | hm2 | hm3 | hm6
  · -- m % 4 = 1 (covers m % 8 = 1 and m % 8 = 5)
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    let r := (Nat.chineseRemainder hcop4m 1 (m - 1)).1
    have hr4 : r ≡ 1 [MOD 4] := (Nat.chineseRemainder hcop4m 1 (m - 1)).2.1
    have hrm : r ≡ m - 1 [MOD m] := (Nat.chineseRemainder hcop4m 1 (m - 1)).2.2
    have hcop_r4 : r.Coprime 4 := coprime_of_modEq hr4 (by decide)
    have hcop_rm : r.Coprime m := coprime_of_modEq hrm (coprime_sub_one_self (by omega))
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 4 * m ≠ 0) (hcop_r4.mul_right hcop_rm)
    have hq4 : q % 4 = 1 := (hqmod.of_mul_right m).trans hr4
    have hqm : q ≡ m - 1 [MOD m] := (hqmod.of_mul_left 4).trans hrm
    have hdvd : m ∣ q + 1 := dvd_add_one_of_modEq_sub_one (by omega) hqm
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
        jacobiSym.mod_left' (int_emod_eq_neg_one_of_dvd hdvd),
        jacobiSym.at_neg_one hmodd, ZMod.χ₄_nat_one_mod_four hm1]
    obtain ⟨b, ⟨c, hc⟩⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    rcases hdvd with ⟨k, hk⟩
    exact ⟨q, b, c, (k : ℤ), by omega, by linarith, by rw [mul_comm]; exact_mod_cast hk⟩
  · -- m % 8 = 2: m = 2 * m0, m0 % 4 = 1
    let m0 := m / 2
    have hm_eq : m = 2 * m0 := by omega
    have hm0_mod : m0 % 4 = 1 := by omega
    by_cases hm0_1 : m0 = 1
    · -- m = 2: take d = 1, b = 1, c = 3, k = 1
      have hm2' : m = 2 := by omega
      exact ⟨1, 1, 3, 1, by omega, by omega, by omega⟩
    have hm0_ge2 : 2 ≤ m0 := by omega
    have hcop8m0 : Nat.Coprime 8 m0 := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
    let r := (Nat.chineseRemainder hcop8m0 1 (m0 - 1)).1
    have hr8 : r ≡ 1 [MOD 8] := (Nat.chineseRemainder hcop8m0 1 (m0 - 1)).2.1
    have hrm0 : r ≡ m0 - 1 [MOD m0] := (Nat.chineseRemainder hcop8m0 1 (m0 - 1)).2.2
    have hcop_r8 : r.Coprime 8 := coprime_of_modEq hr8 (by decide)
    have hcop_rm0 : r.Coprime m0 := coprime_of_modEq hrm0 (coprime_sub_one_self (by omega))
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 8 * m0 ≠ 0) (hcop_r8.mul_right hcop_rm0)
    have hq8 : q % 8 = 1 := (hqmod.of_mul_right m0).trans hr8
    have hq2' : q % 2 = 1 := by omega
    have hqm0 : q ≡ m0 - 1 [MOD m0] := (hqmod.of_mul_left 8).trans hrm0
    have hdvd0 : m0 ∣ q + 1 := dvd_add_one_of_modEq_sub_one (by omega) hqm0
    have hqodd : Odd q := Nat.odd_iff.mpr hq2'
    have hm0odd : Odd m0 := Nat.odd_iff.mpr (by omega)
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hcast : -(m : ℤ) = (-1 : ℤ) * 2 * (m0 : ℤ) := by omega
      have hchi8 : ZMod.χ₈ q = 1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hq2', hq8]
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four (by omega : q % 4 = 1),
        jacobiSym.at_two hqodd, hchi8, one_mul, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hm0odd (by omega : q % 4 = 1),
        jacobiSym.mod_left' (int_emod_eq_neg_one_of_dvd hdvd0),
        jacobiSym.at_neg_one hm0odd, ZMod.χ₄_nat_one_mod_four hm0_mod]
    obtain ⟨b, ⟨c, hc⟩⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    have hdvd : m ∣ q + 1 := by
      have h2 : 2 ∣ q + 1 := by omega
      have hcop2m0 : Nat.Coprime 2 m0 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      rw [hm_eq]; exact hcop2m0.mul_dvd_of_dvd_of_dvd h2 hdvd0
    rcases hdvd with ⟨k, hk⟩
    exact ⟨q, b, c, (k : ℤ), by omega, by linarith, by rw [mul_comm]; exact_mod_cast hk⟩
  · -- m % 8 = 3: d = 2 * q, q % 4 = 1, 2 * q + 1 ≡ 0 [MOD m]
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    let inv2 := (m - 1) / 2
    have hinv2 : 2 * inv2 + 1 = m := by omega
    have hcop_inv2 : inv2.Coprime m := by
      rw [← hinv2, Nat.coprime_comm]
      refine coprime_of_modEq ?_ (Nat.coprime_one_left inv2)
      rw [Nat.ModEq, show 2 * inv2 + 1 = 1 + inv2 * 2 by ring, Nat.add_mul_mod_self_left]
    let r := (Nat.chineseRemainder hcop4m 1 inv2).1
    have hr4 : r ≡ 1 [MOD 4] := (Nat.chineseRemainder hcop4m 1 inv2).2.1
    have hrm : r ≡ inv2 [MOD m] := (Nat.chineseRemainder hcop4m 1 inv2).2.2
    have hcop_r4 : r.Coprime 4 := coprime_of_modEq hr4 (by decide)
    have hcop_rm : r.Coprime m := coprime_of_modEq hrm hcop_inv2
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 4 * m ≠ 0) (hcop_r4.mul_right hcop_rm)
    have hq4 : q % 4 = 1 := (hqmod.of_mul_right m).trans hr4
    have hqm : q ≡ inv2 [MOD m] := (hqmod.of_mul_left 4).trans hrm
    have hdvd : m ∣ 2 * q + 1 := by
      have h1 : 2 * q + 1 ≡ 2 * inv2 + 1 [MOD m] := (hqm.mul_left 2).add_right 1
      rw [hinv2] at h1
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    have hm2' : m % 2 = 1 := by omega
    have hmodd : Odd m := Nat.odd_iff.mpr hm2'
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4]
      have h2q : jacobiSym (2 * (q : ℤ)) m = -1 := by
        have hqeq : (2 * (q : ℤ)) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
          have := int_emod_eq_neg_one_of_dvd hdvd
          push_cast at this
          exact this
        rw [jacobiSym.mod_left' hqeq, jacobiSym.at_neg_one hmodd,
          ZMod.χ₄_nat_three_mod_four (by omega : m % 4 = 3)]
      have h2m : jacobiSym 2 m = -1 := by
        rw [jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hm2', hm3]
      rw [jacobiSym.mul_left, h2m] at h2q
      linarith
    obtain ⟨b0, hb0⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    let b : ℤ := if b0 % 2 = 0 then b0 + (q : ℤ) else b0
    have hbq : (q : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      dsimp only [b]; split_ifs
      · rcases hb0 with ⟨t, ht⟩
        refine ⟨t + 2 * b0 + (q : ℤ), ?_⟩
        linear_combination ht
      · exact hb0
    have hb2 : (2 : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      have hbodd : b % 2 = 1 := by dsimp only [b]; split_ifs <;> omega
      have h1 : (b ^ 2 + (m : ℤ)) % 2 = 0 := by
        have hsq2 : b ^ 2 % 2 = 1 := by
          rw [sq, Int.mul_emod, hbodd]
          norm_num
        omega
      exact Int.dvd_of_emod_eq_zero h1
    have hbd : (2 * (q : ℤ)) ∣ b ^ 2 + (m : ℤ) := by
      have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
        exact_mod_cast (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ q))
      exact hcop.mul_dvd hb2 hbq
    rcases hbd with ⟨c, hc⟩
    rcases hdvd with ⟨k, hk⟩
    exact ⟨2 * q, b, c, (k : ℤ), by omega, by push_cast; linarith,
      by rw [mul_comm (k : ℤ)]; exact_mod_cast hk⟩
  · -- m % 8 = 6: m = 2 * m0, m0 % 4 = 3, m0 ≥ 3
    let m0 := m / 2
    have hm_eq : m = 2 * m0 := by omega
    have hm0_mod : m0 % 4 = 3 := by omega
    have hm0_ge2 : 2 ≤ m0 := by omega
    have hcop8m0 : Nat.Coprime 8 m0 := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
    let r := (Nat.chineseRemainder hcop8m0 3 (m0 - 1)).1
    have hr8 : r ≡ 3 [MOD 8] := (Nat.chineseRemainder hcop8m0 3 (m0 - 1)).2.1
    have hrm0 : r ≡ m0 - 1 [MOD m0] := (Nat.chineseRemainder hcop8m0 3 (m0 - 1)).2.2
    have hcop_r8 : r.Coprime 8 := coprime_of_modEq hr8 (by decide)
    have hcop_rm0 : r.Coprime m0 := coprime_of_modEq hrm0 (coprime_sub_one_self (by omega))
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 8 * m0 ≠ 0) (hcop_r8.mul_right hcop_rm0)
    have hq8 : q % 8 = 3 := (hqmod.of_mul_right m0).trans hr8
    have hq2' : q % 2 = 1 := by omega
    have hqm0 : q ≡ m0 - 1 [MOD m0] := (hqmod.of_mul_left 8).trans hrm0
    have hdvd0 : m0 ∣ q + 1 := dvd_add_one_of_modEq_sub_one (by omega) hqm0
    have hqodd : Odd q := Nat.odd_iff.mpr hq2'
    have hm0odd : Odd m0 := Nat.odd_iff.mpr (by omega)
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hcast : -(m : ℤ) = (-1 : ℤ) * 2 * (m0 : ℤ) := by omega
      have hchi8 : ZMod.χ₈ q = -1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hq2', hq8]
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_three_mod_four (by omega : q % 4 = 3),
        jacobiSym.at_two hqodd, hchi8,
        jacobiSym.quadratic_reciprocity_three_mod_four hm0_mod (by omega : q % 4 = 3),
        jacobiSym.mod_left' (int_emod_eq_neg_one_of_dvd hdvd0),
        jacobiSym.at_neg_one hm0odd, ZMod.χ₄_nat_three_mod_four hm0_mod]
      norm_num
    obtain ⟨b, ⟨c, hc⟩⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    have hdvd : m ∣ q + 1 := by
      have h2 : 2 ∣ q + 1 := by omega
      have hcop2m0 : Nat.Coprime 2 m0 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      rw [hm_eq]; exact hcop2m0.mul_dvd_of_dvd_of_dvd h2 hdvd0
    rcases hdvd with ⟨k, hk⟩
    exact ⟨q, b, c, (k : ℤ), by omega, by linarith, by rw [mul_comm]; exact_mod_cast hk⟩

theorem legendre_three_squares
    (hdet1 : ∀ (G : Matrix (Fin 3) (Fin 3) ℤ), G.IsSymm →
      ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ * M = G.map (Int.cast : ℤ → ℝ) → |M.det| = 1 →
        ∃ v1 v2 v3 : Fin 3 → ℤ,
          v1 ⬝ᵥ G.mulVec v1 = 1 ∧ v2 ⬝ᵥ G.mulVec v2 = 1 ∧ v3 ⬝ᵥ G.mulVec v3 = 1 ∧
          ∀ w : Fin 3 → ℤ, w ⬝ᵥ G.mulVec w =
            (v1 ⬝ᵥ G.mulVec w) ^ 2 + (v2 ⬝ᵥ G.mulVec w) ^ 2 + (v3 ⬝ᵥ G.mulVec w) ^ 2)
    {m : ℕ} (hm0 : 1 ≤ m) (hm4 : m % 4 ≠ 0) (hm8 : m % 8 ≠ 7) :
    ∃ a b c : ℕ, m = a ^ 2 + b ^ 2 + c ^ 2 := by
  by_cases hm1 : m = 1
  · exact ⟨1, 0, 0, by omega⟩
  obtain ⟨d, b, c, k, hdpos, hbc, hkm⟩ := ankeny_params (by omega) hm4 hm8
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![k * (d : ℤ), k * b, (d : ℤ);
       k * b, k * c - 1, b;
       (d : ℤ), b, (m : ℤ)]
  have hGsym : G.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmr_pos)
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdr_pos)
  have hbc_r : (b : ℝ) ^ 2 + (m : ℝ) = (c : ℝ) * (d : ℝ) := by exact_mod_cast hbc
  have hkm_r : (d : ℝ) + 1 = (k : ℝ) * (m : ℝ) := by exact_mod_cast hkm
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(d : ℝ) / Real.sqrt (m : ℝ), (b : ℝ) / Real.sqrt (m : ℝ), Real.sqrt (m : ℝ);
       Real.sqrt (d : ℝ) / Real.sqrt (m : ℝ), (b : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ)), 0;
       0, 1 / Real.sqrt (d : ℝ), 0]
  have hMG : Mᵀ * M = G.map (Int.cast : ℤ → ℝ) := by
    have hsm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmr_pos)
    have hsd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdr_pos)
    have hmr_ne : (m : ℝ) ≠ 0 := hmr_pos.ne'
    have hdr_ne : (d : ℝ) ≠ 0 := hdr_pos.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, G, Matrix.mul_apply, Fin.sum_univ_three]
    · -- (0,0)
      trans ((d : ℝ) ^ 2 + Real.sqrt (d : ℝ) ^ 2) / Real.sqrt (m : ℝ) ^ 2
      · field_simp [hsm]
      · rw [hsd2, hsm2]; field_simp [hmr_ne]; linear_combination hkm_r
    · -- (0,1)
      trans ((d : ℝ) * (b : ℝ) + (b : ℝ)) / Real.sqrt (m : ℝ) ^ 2
      · field_simp [hsm, hsd]
      · rw [hsm2]; field_simp [hmr_ne]; linear_combination (b : ℝ) * hkm_r
    · -- (0,2)
      simp [hsm]
    · -- (1,0)
      trans ((d : ℝ) * (b : ℝ) + (b : ℝ)) / Real.sqrt (m : ℝ) ^ 2
      · field_simp [hsm, hsd]
      · rw [hsm2]; field_simp [hmr_ne]; linear_combination (b : ℝ) * hkm_r
    · -- (1,1)
      trans ((b : ℝ) ^ 2 * Real.sqrt (d : ℝ) ^ 2 + (b : ℝ) ^ 2 + Real.sqrt (m : ℝ) ^ 2) /
          (Real.sqrt (d : ℝ) ^ 2 * Real.sqrt (m : ℝ) ^ 2)
      · field_simp [hsm, hsd]
      · rw [hsd2, hsm2]
        field_simp [hdr_ne, hmr_ne]
        linear_combination ((b : ℝ) ^ 2 + (m : ℝ)) * hkm_r + (k : ℝ) * (m : ℝ) * hbc_r
    · -- (1,2)
      simp [hsm]
    · -- (2,0)
      rw [mul_comm]; simp [hsm]
    · -- (2,1)
      rw [mul_comm]; simp [hsm]
  have hMdet : |M.det| = 1 := by
    have hdet : M.det = 1 := by
      simp only [M, Matrix.det_fin_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hsm, hsd]
      ring
    rw [hdet, abs_one]
  obtain ⟨v1, v2, v3, _, _, _, hrep⟩ := hdet1 G hGsym M hMG hMdet
  let e3 : Fin 3 → ℤ := ![0, 0, 1]
  have he3 : e3 ⬝ᵥ G.mulVec e3 = (m : ℤ) := by
    simp [e3, G, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hsum := hrep e3
  rw [he3] at hsum
  refine ⟨(v1 ⬝ᵥ G.mulVec e3).natAbs, (v2 ⬝ᵥ G.mulVec e3).natAbs, (v3 ⬝ᵥ G.mulVec e3).natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs]
  exact hsum

end OeisA391613.S3
end

theorem OMA.solution : OMA.R_mo_302507_R2.H2 := by
  intro m hm hm4 hm8
  exact OeisA391613.S3.legendre_three_squares OeisA391613.S2.det1_orthonormal_basis
    (by omega) hm4 hm8
