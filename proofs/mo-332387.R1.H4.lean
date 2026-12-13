import OMAReductions.R_mo_332387_R1

-- Step mo-332387.R1.H4: hypothesis H4 of reduction mo-332387.R1
-- Credit: @scipher888
-- H4 := (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x / ((1 + x^2) * (1 + x*y))) = Real.pi * Real.log 2 / 8

open Real MeasureTheory

private lemma inner_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0 : ℝ)..1, x / ((1 + x ^ 2) * (1 + x * y))) =
      Real.log (1 + x) / (1 + x ^ 2) := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => Real.log (1 + x * y) / (1 + x ^ 2))
        (x / ((1 + x ^ 2) * (1 + x * y))) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
    have h1 : HasDerivAt (fun y => 1 + x * y) x y := by
      simpa using (hasDerivAt_id y |>.const_mul x |>.const_add 1)
    have h2 : HasDerivAt (fun y => Real.log (1 + x * y)) (x / (1 + x * y)) y := by
      simpa [div_eq_mul_inv] using h1.log hpos.ne'
    have h3 : HasDerivAt (fun y => Real.log (1 + x * y) / (1 + x ^ 2))
        (x / (1 + x * y) / (1 + x ^ 2)) y := h2.div_const (1 + x ^ 2)
    rwa [div_div, mul_comm (1 + x * y)] at h3
  have hcont : ContinuousOn (fun y => x / ((1 + x ^ 2) * (1 + x * y))) (Set.uIcc 0 1) := by
    apply ContinuousOn.div continuousOn_const
    · exact ContinuousOn.mul continuousOn_const
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    · intro y hy
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
      have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

private lemma tan_sub_pi_div_four {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    1 + Real.tan (Real.pi / 4 - θ) = 2 / (1 + Real.tan θ) := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have htan_nonneg : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin_nonneg hcos_pos.le
  have hcos_sub_pos : 0 < Real.cos (Real.pi / 4 - θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h1p : Real.cos θ + Real.sin θ ≠ 0 := by linarith
  have hsub_ne : Real.cos (Real.pi / 4 - θ) ≠ 0 := hcos_sub_pos.ne'
  have hsub_eq : Real.cos (Real.pi / 4 - θ) =
      √2 / 2 * Real.cos θ + √2 / 2 * Real.sin θ := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hden2 : √2 / 2 * Real.cos θ + √2 / 2 * Real.sin θ ≠ 0 := by
    rw [← hsub_eq]; exact hsub_ne
  field_simp [hcos_pos.ne', h1p, hden2]
  ring

theorem OMA.solution : OMA.R_mo_332387_R1.H4 := by
  have hstep1 :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x / ((1 + x ^ 2) * (1 + x * y))) =
        ∫ x in (0 : ℝ)..1, Real.log (1 + x) / (1 + x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact inner_integral hx.1
  dsimp only [OMA.R_mo_332387_R1.H4]
  rw [hstep1]
  have hcos_pos : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4), 0 < Real.cos θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have htan_nonneg : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4), 0 ≤ Real.tan θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])) hc.le
  have hsub :
      (∫ θ in (0 : ℝ)..(Real.pi / 4), Real.log (1 + Real.tan θ)) =
        ∫ x in (0 : ℝ)..1, Real.log (1 + x) / (1 + x ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := (0 : ℝ)) (b := Real.pi / 4)
      (f := Real.tan) (f' := fun θ => 1 / Real.cos θ ^ 2)
      (g := fun x => Real.log (1 + x) / (1 + x ^ 2))
      (fun θ hθ => Real.hasDerivAt_tan (hcos_pos θ hθ).ne')
      (by
        apply ContinuousOn.div continuousOn_const
        · exact (Real.continuous_cos.continuousOn).pow 2
        · intro θ hθ; exact pow_ne_zero 2 (hcos_pos θ hθ).ne')
      (by
        apply ContinuousOn.div
        · apply ContinuousOn.log (continuousOn_const.add continuousOn_id)
          intro x hx
          rcases hx with ⟨θ, hθ, rfl⟩
          dsimp only [Pi.add_apply, id_eq]
          linarith [htan_nonneg θ hθ]
        · exact continuousOn_const.add (continuousOn_id.pow 2)
        · intro x _; positivity)
    rw [Real.tan_zero, Real.tan_pi_div_four] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only [Function.comp_apply]
    have hc : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    have hsec : 1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hc]
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsec]
    field_simp [hc]
  rw [← hsub]
  set I := ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.log (1 + Real.tan θ)
  have hcont_log : ContinuousOn (fun θ => Real.log (1 + Real.tan θ)) (Set.uIcc 0 (Real.pi / 4)) := by
    apply ContinuousOn.log
    · apply continuousOn_const.add
      intro θ hθ
      exact (Real.continuousAt_tan.mpr (hcos_pos θ hθ).ne').continuousWithinAt
    · intro θ hθ
      linarith [htan_nonneg θ hθ]
  have hsym :
      (∫ θ in (0 : ℝ)..(Real.pi / 4), Real.log (1 + Real.tan (Real.pi / 4 - θ))) = I := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ => Real.log (1 + Real.tan θ)) (Real.pi / 4) (a := (0 : ℝ)) (b := Real.pi / 4)
    simpa [I] using h
  have hcont_sym : ContinuousOn (fun θ => Real.log (1 + Real.tan (Real.pi / 4 - θ)))
      (Set.uIcc 0 (Real.pi / 4)) := by
    have hmaps : Set.MapsTo (fun θ => Real.pi / 4 - θ) (Set.uIcc 0 (Real.pi / 4))
        (Set.uIcc 0 (Real.pi / 4)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ ⊢
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    exact hcont_log.comp (continuousOn_const.sub continuousOn_id) hmaps
  have h2I : I + I = Real.pi * Real.log 2 / 4 := by
    calc I + I
        = (∫ θ in (0 : ℝ)..(Real.pi / 4), Real.log (1 + Real.tan θ)) +
          (∫ θ in (0 : ℝ)..(Real.pi / 4), Real.log (1 + Real.tan (Real.pi / 4 - θ))) := by
            rw [hsym]
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 4),
            (Real.log (1 + Real.tan θ) + Real.log (1 + Real.tan (Real.pi / 4 - θ))) := by
            rw [← intervalIntegral.integral_add hcont_log.intervalIntegrable hcont_sym.intervalIntegrable]
      _ = ∫ _θ in (0 : ℝ)..(Real.pi / 4), Real.log 2 := by
            apply intervalIntegral.integral_congr
            intro θ hθ
            dsimp only
            have ht := htan_nonneg θ hθ
            rw [Set.uIcc_of_le (by positivity)] at hθ
            rw [tan_sub_pi_div_four hθ.1 hθ.2]
            rw [← Real.log_mul (by linarith) (by positivity)]
            congr 1
            field_simp [show (1 : ℝ) + Real.tan θ ≠ 0 by linarith]
      _ = Real.pi * Real.log 2 / 4 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
  linarith
