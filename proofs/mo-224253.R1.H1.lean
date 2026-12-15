import OMAReductions.R_mo_224253_R1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

-- Step mo-224253.R1.H1: hypothesis H1 of reduction mo-224253.R1
-- Credit: @scipher888

namespace OMA_mo_224253_R1_H1

open Filter Real BigOperators
open scoped Topology

private noncomputable def eulerLog (r : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)

private noncomputable def amplitude (r : ℕ) : ℝ :=
  OMA.S_mo_224253.coefficient r ^ (1 / ((r : ℝ) + 1))

private noncomputable def scale (r n : ℕ) : ℝ :=
  (n : ℝ) ^ ((r : ℝ) / (r + 1))

private noncomputable def temperature (r n : ℕ) : ℝ :=
  amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))

private noncomputable def muInfty (r : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * Real.cosh (((k : ℝ) + 1) * t) /
    (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1)

private abbrev DiagSet (r n : ℕ) :=
  {s : Multiset (Fin r → ℕ) //
    (∀ v ∈ s, ∀ i, Odd (v i)) ∧ ∀ i, (s.map (fun v => v i)).sum = n}

private def oddSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun j => 2 * j + 1)

private def oddBox (r n : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ : Fin r => oddSet n)

/-! ### 1. Basic 1D geometric and hyperbolic series -/

private lemma two_sinh_eq (x : ℝ) : 2 * Real.sinh x = Real.exp x - Real.exp (-x) := by
  rw [Real.sinh_eq]; ring

private lemma two_cosh_eq (x : ℝ) : 2 * Real.cosh x = Real.exp x + Real.exp (-x) := by
  rw [Real.cosh_eq]; ring

private lemma two_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < 2 * Real.sinh x :=
  mul_pos two_pos (Real.sinh_pos_iff.mpr hx)

private lemma exp_neg_two_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-2 * x) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

private lemma one_sub_exp_neg_two_eq (x : ℝ) :
    1 - Real.exp (-2 * x) = Real.exp (-x) * (2 * Real.sinh x) := by
  rw [two_sinh_eq, mul_sub, ← Real.exp_add, ← Real.exp_add]
  have h1 : -x + x = 0 := by ring
  have h2 : -x + -x = -2 * x := by ring
  rw [h1, h2, Real.exp_zero]

private lemma odd_exp_eq (x : ℝ) (j : ℕ) :
    Real.exp (-x * (2 * (j : ℝ) + 1)) = Real.exp (-x) * (Real.exp (-2 * x)) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

private lemma hasSum_odd_exp {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => Real.exp (-x * (2 * (j : ℝ) + 1))) ((2 * Real.sinh x)⁻¹) := by
  have hlt : Real.exp (-2 * x) < 1 := exp_neg_two_lt_one hx
  have hnn : 0 ≤ Real.exp (-2 * x) := (Real.exp_pos _).le
  have hgeom := (hasSum_geometric_of_lt_one hnn hlt).mul_left (Real.exp (-x))
  have hval : Real.exp (-x) * (1 - Real.exp (-2 * x))⁻¹ = (2 * Real.sinh x)⁻¹ := by
    rw [one_sub_exp_neg_two_eq, mul_inv]
    have hpos : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [hval] at hgeom
  exact hgeom.congr_fun (fun j => odd_exp_eq x j)

private lemma summable_odd_exp {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => Real.exp (-x * (2 * (j : ℝ) + 1))) :=
  (hasSum_odd_exp hx).summable

private lemma tsum_odd_exp {x : ℝ} (hx : 0 < x) :
    ∑' j : ℕ, Real.exp (-x * (2 * (j : ℝ) + 1)) = (2 * Real.sinh x)⁻¹ :=
  (hasSum_odd_exp hx).tsum_eq

private lemma sum_odd_exp_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-x * (2 * (j : ℝ) + 1)) =
      (1 - Real.exp (-2 * (n : ℝ) * x)) / (2 * Real.sinh x) := by
  have hcongr : ∑ j ∈ Finset.range n, Real.exp (-x * (2 * (j : ℝ) + 1)) =
      Real.exp (-x) * ∑ j ∈ Finset.range n, (Real.exp (-2 * x)) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => odd_exp_eq x j)
  rw [hcongr, geom_sum_eq (exp_neg_two_lt_one hx).ne, ← Real.exp_nat_mul]
  have h1 : (n : ℝ) * (-2 * x) = -2 * (n : ℝ) * x := by ring
  rw [h1]
  have hsub : Real.exp (-2 * x) - 1 = -(1 - Real.exp (-2 * x)) := by ring
  have hsub' : Real.exp (-2 * (n : ℝ) * x) - 1 = -(1 - Real.exp (-2 * (n : ℝ) * x)) := by ring
  rw [hsub, hsub', neg_div_neg_eq, one_sub_exp_neg_two_eq]
  have he : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  have hs : 2 * Real.sinh x ≠ 0 := (two_sinh_pos hx).ne'
  field_simp

private lemma hasSum_nat_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => (j : ℝ) * u ^ j) (u / (1 - u) ^ 2) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1)
  simpa using h

private lemma hasSum_odd_mul_exp {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => (2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1)))
      (2 * Real.cosh x / (2 * Real.sinh x) ^ 2) := by
  set u := Real.exp (-2 * x)
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := exp_neg_two_lt_one hx
  have h1 := (hasSum_nat_mul_pow hu0 hu1).mul_left (2 * Real.exp (-x))
  have h2 := (hasSum_geometric_of_lt_one hu0 hu1).mul_left (Real.exp (-x))
  have hsum := h1.add h2
  have hval : 2 * Real.exp (-x) * (u / (1 - u) ^ 2) + Real.exp (-x) * (1 - u)⁻¹ =
      2 * Real.cosh x / (2 * Real.sinh x) ^ 2 := by
    have h1u : 1 - u = Real.exp (-x) * (2 * Real.sinh x) := one_sub_exp_neg_two_eq x
    have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
    have hs_ne : 2 * Real.sinh x ≠ 0 := (two_sinh_pos hx).ne'
    have he_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have hnum : 2 * Real.exp (-x) * u + Real.exp (-x) * (1 - u) =
        Real.exp (-x) ^ 2 * (2 * Real.cosh x) := by
      rw [two_cosh_eq]
      have hu_eq : u = Real.exp (-x) ^ 2 := by
        dsimp only [u]; rw [sq, ← Real.exp_add]; congr 1; ring
      have he_inv : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc 2 * Real.exp (-x) * u + Real.exp (-x) * (1 - u)
          = Real.exp (-x) * (1 + u) := by ring
        _ = Real.exp (-x) * (Real.exp (-x) * Real.exp x + Real.exp (-x) ^ 2) := by rw [he_inv, hu_eq]
        _ = Real.exp (-x) ^ 2 * (Real.exp x + Real.exp (-x)) := by ring
    calc 2 * Real.exp (-x) * (u / (1 - u) ^ 2) + Real.exp (-x) * (1 - u)⁻¹
        = (2 * Real.exp (-x) * u + Real.exp (-x) * (1 - u)) / (1 - u) ^ 2 := by field_simp
      _ = (Real.exp (-x) ^ 2 * (2 * Real.cosh x)) / (Real.exp (-x) * (2 * Real.sinh x)) ^ 2 := by
          rw [hnum, h1u]
      _ = 2 * Real.cosh x / (2 * Real.sinh x) ^ 2 := by
          rw [mul_pow]; field_simp
  rw [hval] at hsum
  exact hsum.congr_fun (fun j => by rw [odd_exp_eq x j]; ring)

private lemma summable_odd_mul_exp {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => (2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1))) :=
  (hasSum_odd_mul_exp hx).summable

private lemma tsum_odd_mul_exp {x : ℝ} (hx : 0 < x) :
    ∑' j : ℕ, (2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1)) =
      2 * Real.cosh x / (2 * Real.sinh x) ^ 2 :=
  (hasSum_odd_mul_exp hx).tsum_eq

private lemma sum_odd_mul_exp_ge {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x)) *
      (2 * Real.cosh x / (2 * Real.sinh x) ^ 2) ≤
    ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1)) := by
  have hs := summable_odd_mul_exp hx
  have hsplit := hs.sum_add_tsum_nat_add n
  rw [tsum_odd_mul_exp hx] at hsplit
  have htail : ∑' j : ℕ, (2 * ((j + n : ℕ) : ℝ) + 1) *
        Real.exp (-x * (2 * ((j + n : ℕ) : ℝ) + 1)) ≤
      (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x) *
        (2 * Real.cosh x / (2 * Real.sinh x) ^ 2) := by
    have hpt : ∀ j : ℕ,
        (2 * ((j + n : ℕ) : ℝ) + 1) * Real.exp (-x * (2 * ((j + n : ℕ) : ℝ) + 1)) ≤
        (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x) *
          ((2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1))) := by
      intro j
      have hexp : Real.exp (-x * (2 * ((j + n : ℕ) : ℝ) + 1)) =
          Real.exp (-2 * (n : ℝ) * x) * Real.exp (-x * (2 * (j : ℝ) + 1)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      have hcoef : (2 * ((j + n : ℕ) : ℝ) + 1) ≤ (2 * (n : ℝ) + 1) * (2 * (j : ℝ) + 1) := by
        push_cast; nlinarith
      have hpos : 0 ≤ Real.exp (-2 * (n : ℝ) * x) * Real.exp (-x * (2 * (j : ℝ) + 1)) := by positivity
      calc (2 * ((j + n : ℕ) : ℝ) + 1) *
            (Real.exp (-2 * (n : ℝ) * x) * Real.exp (-x * (2 * (j : ℝ) + 1)))
          ≤ ((2 * (n : ℝ) + 1) * (2 * (j : ℝ) + 1)) *
            (Real.exp (-2 * (n : ℝ) * x) * Real.exp (-x * (2 * (j : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hcoef hpos
        _ = (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x) *
            ((2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1))) := by ring
    have hs_tail : Summable (fun j : ℕ =>
        (2 * ((j + n : ℕ) : ℝ) + 1) * Real.exp (-x * (2 * ((j + n : ℕ) : ℝ) + 1))) :=
      (summable_nat_add_iff n).mpr hs
    have hs_rhs := hs.mul_left ((2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x))
    calc ∑' j : ℕ, (2 * ((j + n : ℕ) : ℝ) + 1) * Real.exp (-x * (2 * ((j + n : ℕ) : ℝ) + 1))
        ≤ ∑' j : ℕ, (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x) *
            ((2 * (j : ℝ) + 1) * Real.exp (-x * (2 * (j : ℝ) + 1))) :=
          hs_tail.tsum_le_tsum hpt hs_rhs
      _ = (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * x) *
            (2 * Real.cosh x / (2 * Real.sinh x) ^ 2) := by
          rw [tsum_mul_left, tsum_odd_mul_exp hx]
  linarith

private lemma hasSum_sq_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) ^ 2) * u ^ j) (u * (1 + u) / (1 - u) ^ 3) := by
  have h1 := hasSum_nat_mul_pow hu0 hu1
  have h0 := hasSum_geometric_of_lt_one hu0 hu1
  -- (j + 1)^2 u^(j+1) - j^2 u^j telescopes, or use Cauchy product / direct sum_range
  -- Even simpler: prove Summable via comparison with geometric, then use (1 - u) * ∑ j^2 u^j
  have hsum : Summable (fun j : ℕ => ((j : ℝ) ^ 2) * u ^ j) := by
    have hlt : ‖u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1
    have := summable_pow_mul_geometric_of_norm_lt_one 2 hlt
    simpa [mul_comm] using this
  -- Compute tsum using shift j ↦ j + 1:
  have hshift := hsum.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one, zero_add] at hshift
  have hexpand : ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2) * u ^ (j + 1) =
      u * (∑' j : ℕ, ((j : ℝ) ^ 2) * u ^ j + 2 * ∑' j : ℕ, (j : ℝ) * u ^ j + ∑' j : ℕ, u ^ j) := by
    have hfun : (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 2) * u ^ (j + 1)) =
        fun j : ℕ => u * (((j : ℝ) ^ 2) * u ^ j + 2 * ((j : ℝ) * u ^ j) + u ^ j) := by
      ext j; push_cast; rw [pow_succ]; ring
    rw [hfun, tsum_mul_left,
      Summable.tsum_add (hsum.add (h1.summable.mul_left 2)) h0.summable,
      Summable.tsum_add hsum (h1.summable.mul_left 2), tsum_mul_left]
  rw [hexpand, h1.tsum_eq, h0.tsum_eq] at hshift
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have heq : ∑' j : ℕ, ((j : ℝ) ^ 2) * u ^ j = u * (1 + u) / (1 - u) ^ 3 := by
    have hlin : (1 - u) * ∑' j : ℕ, ((j : ℝ) ^ 2) * u ^ j =
        u * (2 * (u / (1 - u) ^ 2) + (1 - u)⁻¹) := by linarith
    calc ∑' j : ℕ, ((j : ℝ) ^ 2) * u ^ j
        = (u * (2 * (u / (1 - u) ^ 2) + (1 - u)⁻¹)) / (1 - u) := by
          rw [← hlin]; field_simp
      _ = u * (1 + u) / (1 - u) ^ 3 := by field_simp; ring
  rw [← heq]
  exact hsum.hasSum

private lemma summable_odd_sq_exp {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => ((2 * (j : ℝ) + 1) ^ 2) * Real.exp (-x * (2 * (j : ℝ) + 1))) := by
  set u := Real.exp (-2 * x)
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := exp_neg_two_lt_one hx
  have h2 := (hasSum_sq_mul_pow hu0 hu1).summable.mul_left (4 * Real.exp (-x))
  have h1 := (hasSum_nat_mul_pow hu0 hu1).summable.mul_left (4 * Real.exp (-x))
  have h0 := (hasSum_geometric_of_lt_one hu0 hu1).summable.mul_left (Real.exp (-x))
  exact ((h2.add h1).add h0).congr (fun j => by rw [odd_exp_eq x j]; ring)

private lemma tsum_odd_sq_exp_le {x : ℝ} (hx : 0 < x) :
    ∑' j : ℕ, ((2 * (j : ℝ) + 1) ^ 2) * Real.exp (-x * (2 * (j : ℝ) + 1)) ≤ 216 / x ^ 3 := by
  set u := Real.exp (-2 * x)
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := exp_neg_two_lt_one hx
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h2 := (hasSum_sq_mul_pow hu0 hu1).mul_left (4 * Real.exp (-x))
  have h1 := (hasSum_nat_mul_pow hu0 hu1).mul_left (4 * Real.exp (-x))
  have h0 := (hasSum_geometric_of_lt_one hu0 hu1).mul_left (Real.exp (-x))
  have hsum : HasSum (fun j : ℕ => ((2 * (j : ℝ) + 1) ^ 2) * Real.exp (-x * (2 * (j : ℝ) + 1)))
      (4 * Real.exp (-x) * (u * (1 + u) / (1 - u) ^ 3) +
        4 * Real.exp (-x) * (u / (1 - u) ^ 2) + Real.exp (-x) * (1 - u)⁻¹) :=
    ((h2.add h1).add h0).congr_fun (fun j => by rw [odd_exp_eq x j]; ring)
  rw [hsum.tsum_eq]
  have hstep1 : 4 * Real.exp (-x) * (u * (1 + u) / (1 - u) ^ 3) +
      4 * Real.exp (-x) * (u / (1 - u) ^ 2) + Real.exp (-x) * (1 - u)⁻¹ ≤
      8 * Real.exp (-x) / (1 - u) ^ 3 := by
    have he0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    have hident : 4 * Real.exp (-x) * (u * (1 + u) / (1 - u) ^ 3) +
        4 * Real.exp (-x) * (u / (1 - u) ^ 2) + Real.exp (-x) * (1 - u)⁻¹ =
        Real.exp (-x) * (1 + 6 * u + u ^ 2) / (1 - u) ^ 3 := by
      field_simp; ring
    rw [hident]
    apply div_le_div_of_nonneg_right _ (pow_nonneg h1u.le 3)
    have hpoly : 1 + 6 * u + u ^ 2 ≤ 8 := by nlinarith
    nlinarith
  -- Now show exp(-x) / (1 - u)^3 ≤ 27 / x^3
  have hexp1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hu_le : u ≤ 1 / (1 + 2 * x) := by
    have hpos : 0 < 1 + 2 * x := by linarith
    rw [le_div_iff₀ hpos]
    have : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    nlinarith [Real.exp_pos (-2 * x)]
  have h1u_ge : 2 * x / (1 + 2 * x) ≤ 1 - u := by
    have hpos : 0 < 1 + 2 * x := by linarith
    have : 2 * x / (1 + 2 * x) = 1 - 1 / (1 + 2 * x) := by field_simp; ring
    linarith
  have hexp2 : 1 + 2 * x ≤ 6 * Real.exp (x / 3) := by
    have := Real.add_one_le_exp (x / 3)
    linarith
  have hbase : x * Real.exp (-x / 3) ≤ 3 * (1 - u) := by
    have hpos : 0 < 1 + 2 * x := by linarith
    have he3 : Real.exp (-x / 3) * Real.exp (x / 3) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    have hprod : (1 + 2 * x) * Real.exp (-x / 3) ≤ 6 := by
      have := mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos (-x / 3)).le
      nlinarith
    calc x * Real.exp (-x / 3)
        = (2 * x / (1 + 2 * x)) * ((1 + 2 * x) * Real.exp (-x / 3) / 2) := by field_simp
      _ ≤ (1 - u) * (6 / 2) := by
          apply mul_le_mul h1u_ge (by linarith) (by positivity) h1u.le
      _ = 3 * (1 - u) := by ring
  have hcube : x ^ 3 * Real.exp (-x) ≤ 27 * (1 - u) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hbase 3
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hpow
    have h3 : (3 : ℕ) * (-x / 3) = -x := by push_cast; ring
    rw [h3] at hpow
    linarith
  have hstep2 : 8 * Real.exp (-x) / (1 - u) ^ 3 ≤ 216 / x ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos h1u 3) (pow_pos hx 3)]
    linarith
  exact hstep1.trans hstep2

/-! ### 2. Summability and leading asymptotics of `eulerLog` and `muInfty` -/

private lemma weight_summable {r : ℕ} (hr : 0 < r) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (show 1 < r + 1 by omega))

private lemma eulerLog_summable {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)) := by
  apply Summable.of_nonneg_of_le (fun k => by
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have hs := two_sinh_pos hx
    positivity)
  · intro k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hx : 0 < ((k : ℝ) + 1) * t := mul_pos hk ht
    have hsinh : ((k : ℝ) + 1) * t ≤ Real.sinh (((k : ℝ) + 1) * t) :=
      Real.self_le_sinh_iff.mpr hx.le
    have h2 : 2 * (((k : ℝ) + 1) * t) ≤ 2 * Real.sinh (((k : ℝ) + 1) * t) := by linarith
    have hpow : (2 * (((k : ℝ) + 1) * t)) ^ r ≤ (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r :=
      pow_le_pow_left₀ (by positivity) h2 r
    calc 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
        ≤ 1 / (((k : ℝ) + 1) * (2 * (((k : ℝ) + 1) * t)) ^ r) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hpow hk.le)
      _ = (1 / (2 * t) ^ r) * (1 / ((k : ℝ) + 1) ^ (r + 1)) := by
          rw [mul_pow, mul_pow, mul_pow, pow_succ]; field_simp
  · exact (weight_summable hr).mul_left (1 / (2 * t) ^ r)

private lemma x_sq_two_cosh_div_two_sinh_sq_le {x : ℝ} (hx : 0 < x) :
    x ^ 2 * (2 * Real.cosh x) / (2 * Real.sinh x) ^ 2 ≤ 8 := by
  have hexp1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hu_le : Real.exp (-2 * x) ≤ 1 / (1 + 2 * x) := by
    have hpos : 0 < 1 + 2 * x := by linarith
    rw [le_div_iff₀ hpos]
    have : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    nlinarith [Real.exp_pos (-2 * x)]
  have h1u_ge : 2 * x / (1 + 2 * x) ≤ 1 - Real.exp (-2 * x) := by
    have hpos : 0 < 1 + 2 * x := by linarith
    have : 2 * x / (1 + 2 * x) = 1 - 1 / (1 + 2 * x) := by field_simp; ring
    linarith
  have h2sinh_ge : Real.exp x * (2 * x / (1 + 2 * x)) ≤ 2 * Real.sinh x := by
    have hEq : 2 * Real.sinh x = Real.exp x * (1 - Real.exp (-2 * x)) := by
      rw [two_sinh_eq, mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left h1u_ge (Real.exp_pos x).le
  have h2cosh_le : 2 * Real.cosh x ≤ 2 * Real.exp x := by
    rw [two_cosh_eq]
    have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp2 : 1 + 2 * x ≤ 4 * Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2)
    linarith
  have hsq2 : (1 + 2 * x) ^ 2 ≤ 16 * Real.exp x := by
    have hpow := pow_le_pow_left₀ (by linarith) hexp2 2
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have h2 : (2 : ℕ) * (x / 2) = x := by push_cast; ring
    rw [h2] at hpow
    linarith
  have hpos : 0 < 1 + 2 * x := by linarith
  have hs_pos : 0 < 2 * Real.sinh x := two_sinh_pos hx
  rw [div_le_iff₀ (pow_pos hs_pos 2)]
  have hlb : (Real.exp x * (2 * x / (1 + 2 * x))) ^ 2 ≤ (2 * Real.sinh x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2sinh_ge 2
  calc x ^ 2 * (2 * Real.cosh x)
      ≤ x ^ 2 * (2 * Real.exp x) := mul_le_mul_of_nonneg_left h2cosh_le (sq_nonneg x)
    _ ≤ 8 * (Real.exp x * (2 * x / (1 + 2 * x))) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow]
        rw [← sub_nonneg]
        have heq : 8 * (Real.exp x ^ 2 * (2 ^ 2 * x ^ 2 / (1 + 2 * x) ^ 2)) -
            x ^ 2 * (2 * Real.exp x) =
            2 * x ^ 2 * Real.exp x * (16 * Real.exp x - (1 + 2 * x) ^ 2) / (1 + 2 * x) ^ 2 := by
          field_simp; ring
        rw [heq]
        have : 0 ≤ 16 * Real.exp x - (1 + 2 * x) ^ 2 := by linarith
        positivity
    _ ≤ 8 * (2 * Real.sinh x) ^ 2 := by linarith

private lemma muInfty_leading {r : ℕ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => t ^ (r + 1) * muInfty r t) (𝓝[>] 0) (𝓝 (OMA.S_mo_224253.coefficient r)) := by
  let weight (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
  let f (t : ℝ) (k : ℕ) : ℝ :=
    weight k * (Real.cosh (((k : ℝ) + 1) * t) *
      ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1))
  have hdamp : Tendsto (fun x : ℝ => x / Real.sinh x) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
    simpa using h.inv₀ (by norm_num)
  have hterm (k : ℕ) : Tendsto (fun t => f t k) (𝓝[>] 0) (𝓝 (weight k)) := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hm : Tendsto (fun t : ℝ => ((k : ℝ) + 1) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul
          (tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos hk ht
    have hcosh : Tendsto (fun x : ℝ => Real.cosh x) (𝓝[>] 0) (𝓝 1) := by
      have hc : Tendsto Real.cosh (𝓝 0) (𝓝 (Real.cosh 0)) :=
        Real.continuous_cosh.continuousAt.tendsto
      rw [Real.cosh_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t => Real.cosh (((k : ℝ) + 1) * t) *
        ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (hcosh.comp hm).mul ((hdamp.comp hm).pow (r + 1))
    simpa [f] using (tendsto_const_nhds (x := weight k)).mul hprod
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ‖f t k‖ ≤ 16 * weight k := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have hs := Real.sinh_pos_iff.mpr hx
    have hc : 0 < Real.cosh (((k : ℝ) + 1) * t) := Real.cosh_pos _
    have hw : 0 ≤ weight k := by dsimp [weight]; positivity
    have hd : ((k : ℝ) + 1) * t / Real.sinh (((k : ℝ) + 1) * t) ≤ 1 :=
      (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr hx.le)
    have hsq := x_sq_two_cosh_div_two_sinh_sq_le hx
    have h2 : Real.cosh (((k : ℝ) + 1) * t) *
        ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ 2 ≤ 16 := by
      have heq : Real.cosh (((k : ℝ) + 1) * t) *
          ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ 2 =
          2 * ((((k : ℝ) + 1) * t) ^ 2 * (2 * Real.cosh (((k : ℝ) + 1) * t)) /
            (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2) := by
        field_simp
      rw [heq]; linarith
    have hr1 : r + 1 = 2 + (r - 1) := by omega
    have hpow_le : Real.cosh (((k : ℝ) + 1) * t) *
        ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1) ≤ 16 := by
      rw [hr1, pow_add, ← mul_assoc]
      calc Real.cosh (((k : ℝ) + 1) * t) *
            ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ 2 *
            ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ (r - 1)
          ≤ Real.cosh (((k : ℝ) + 1) * t) *
            ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left (pow_le_one₀ (div_nonneg hx.le hs.le) hd) (by positivity)
        _ ≤ 16 := by linarith
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  have h := tendsto_tsum_of_dominated_convergence ((weight_summable hr).mul_left 16) hterm hb
  have scaled := h.div_const ((2 : ℝ) ^ r)
  apply scaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change (∑' k, f t k) / 2 ^ r = t ^ (r + 1) * muInfty r t
  dsimp only [muInfty]
  rw [← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro k
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hs : Real.sinh (((k : ℝ) + 1) * t) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  dsimp [f, weight]
  rw [div_pow, mul_pow, mul_pow, pow_succ 2 r]
  field_simp

private lemma muInfty_summable {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => 2 * Real.cosh (((k : ℝ) + 1) * t) /
      (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1)) := by
  apply Summable.of_nonneg_of_le (fun k => by
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have hs := two_sinh_pos hx
    have hc := Real.cosh_pos (((k : ℝ) + 1) * t)
    positivity)
  · intro k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hx : 0 < ((k : ℝ) + 1) * t := mul_pos hk ht
    have hs := Real.sinh_pos_iff.mpr hx
    have hsq := x_sq_two_cosh_div_two_sinh_sq_le hx
    have h1 : (((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t) ≤ 1 :=
      (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr hx.le)
    have hr1 : r + 1 = 2 + (r - 1) := by omega
    have hbound : 2 * Real.cosh (((k : ℝ) + 1) * t) /
        (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1) ≤
        (8 / (2 ^ (r - 1) * t ^ (r + 1))) * (1 / ((k : ℝ) + 1) ^ (r + 1)) := by
      have h2sinh : 2 * (((k : ℝ) + 1) * t) ≤ 2 * Real.sinh (((k : ℝ) + 1) * t) := by
        linarith [Real.self_le_sinh_iff.mpr hx.le]
      conv_lhs => rw [hr1, pow_add, ← div_div]
      calc 2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2 /
            (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r - 1)
          ≤ (8 / (((k : ℝ) + 1) * t) ^ 2) / (2 * (((k : ℝ) + 1) * t)) ^ (r - 1) := by
            apply div_le_div₀ (by positivity)
            · rw [le_div_iff₀ (pow_pos hx 2)]
              have := hsq
              rw [div_le_iff₀ (pow_pos (two_sinh_pos hx) 2)] at this
              rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (two_sinh_pos hx) 2)]
              linarith
            · exact pow_pos (by positivity) (r - 1)
            · exact pow_le_pow_left₀ (by positivity) h2sinh (r - 1)
        _ = (8 / (2 ^ (r - 1) * t ^ (r + 1))) * (1 / ((k : ℝ) + 1) ^ (r + 1)) := by
            rw [hr1, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
            field_simp
    exact hbound
  · exact (weight_summable hr).mul_left (8 / (2 ^ (r - 1) * t ^ (r + 1)))

/-! ### 3. Combinatorial helpers and the upper bound -/

private lemma oddSet_mem_odd {n a : ℕ} (ha : a ∈ oddSet n) : Odd a := by
  rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
  exact ⟨j, rfl⟩

private lemma mem_oddSet_of_odd_le {n a : ℕ} (hodd : Odd a) (hle : a ≤ n) : a ∈ oddSet n := by
  rcases hodd with ⟨j, rfl⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

private lemma oddBox_mem_odd {r n : ℕ} {v : Fin r → ℕ} (hv : v ∈ oddBox r n) (i : Fin r) :
    Odd (v i) :=
  oddSet_mem_odd ((Fintype.mem_piFinset.mp hv) i)

private lemma vec_mem_oddBox_of_mem_diag {r n : ℕ} {s : DiagSet r n} {v : Fin r → ℕ}
    (hv : v ∈ s.1) : v ∈ oddBox r n := by
  rw [oddBox, Fintype.mem_piFinset]
  intro i
  apply mem_oddSet_of_odd_le (s.2.1 v hv i)
  have hle : v i ≤ (s.1.map (fun w => w i)).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun w => w i) hv)
  linarith [s.2.2 i]

private lemma count_lt_succ_of_diag {r n : ℕ} (hr : 0 < r) (s : DiagSet r n) (v : Fin r → ℕ) :
    s.1.count v < n + 1 := by
  have hcard : s.1.card ≤ n := by
    let i0 : Fin r := ⟨0, hr⟩
    have h1 : ∀ w ∈ s.1, 1 ≤ w i0 := by
      intro w hw
      rcases s.2.1 w hw i0 with ⟨k, hk⟩
      omega
    have hsum : s.1.card ≤ (s.1.map (fun w => w i0)).sum := by
      have haux : ∀ M : Multiset (Fin r → ℕ), (∀ w ∈ M, 1 ≤ w i0) →
          M.card ≤ (M.map (fun w => w i0)).sum := by
        intro M
        induction M using Multiset.induction with
        | empty => intro _; simp
        | cons a m ih =>
          intro hM
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have ha : 1 ≤ a i0 := hM a (Multiset.mem_cons_self a m)
          have hm := ih (fun w hw => hM w (Multiset.mem_cons_of_mem hw))
          omega
      exact haux s.1 h1
    linarith [s.2.2 i0]
  have hle : s.1.count v ≤ s.1.card := Multiset.count_le_card v s.1
  omega

private lemma diagSet_finite {r n : ℕ} (hr : 0 < r) : Finite (DiagSet r n) := by
  let f : DiagSet r n → (oddBox r n → Fin (n + 1)) :=
    fun s v => ⟨s.1.count v.1, count_lt_succ_of_diag hr s v.1⟩
  have hf : Function.Injective f := by
    intro s1 s2 h
    ext v
    by_cases hv : v ∈ oddBox r n
    · have := congr_fun h ⟨v, hv⟩
      exact congr_arg Fin.val this
    · have h1 : s1.1.count v = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => hv (vec_mem_oddBox_of_mem_diag hm))
      have h2 : s2.1.count v = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => hv (vec_mem_oddBox_of_mem_diag hm))
      omega
  exact Finite.of_injective f hf

private lemma diagonalCount_pos {r n : ℕ} (hr : 0 < r) :
    0 < OMA.S_mo_224253.diagonalCount r n := by
  have : Finite (DiagSet r n) := diagSet_finite hr
  have : Nonempty (DiagSet r n) := ⟨⟨Multiset.replicate n (fun _ => 1),
    ⟨fun v hv i => by
        rw [Multiset.mem_replicate] at hv
        rw [hv.2]; exact ⟨0, rfl⟩,
     fun i => by simp⟩⟩⟩
  exact Nat.card_pos

private noncomputable def vecWeight (t : ℝ) {r : ℕ} (v : Fin r → ℕ) : ℝ :=
  Real.exp (-t * ∑ i : Fin r, (v i : ℝ))

private lemma vecWeight_pos (t : ℝ) {r : ℕ} (v : Fin r → ℕ) : 0 < vecWeight t v :=
  Real.exp_pos _

private lemma vecWeight_lt_one {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t)
    {v : Fin r → ℕ} (hv : ∀ i, Odd (v i)) : vecWeight t v < 1 := by
  unfold vecWeight
  rw [Real.exp_lt_one_iff]
  have hsum : (1 : ℝ) ≤ ∑ i : Fin r, (v i : ℝ) := by
    let i0 : Fin r := ⟨0, hr⟩
    have h1 : (1 : ℝ) ≤ (v i0 : ℝ) := by
      rcases hv i0 with ⟨k, hk⟩; exact_mod_cast (show 1 ≤ v i0 by omega)
    exact h1.trans (Finset.single_le_sum (fun i _ => Nat.cast_nonneg (v i)) (Finset.mem_univ i0))
  nlinarith

private lemma sum_count_mul_coord {r n : ℕ} (s : DiagSet r n) (i : Fin r) :
    ∑ v ∈ oddBox r n, s.1.count v * v i = n := by
  have hsub : ∀ v ∈ s.1, v ∈ oddBox r n := fun v hv => vec_mem_oddBox_of_mem_diag hv
  have hmap : ∀ M : Multiset (Fin r → ℕ), (∀ v ∈ M, v ∈ oddBox r n) →
      ∑ v ∈ oddBox r n, M.count v * v i = (M.map (fun w => w i)).sum := by
    intro M
    induction M using Multiset.induction with
    | empty => intro _; simp
    | cons a m ih =>
      intro hM
      have ha : a ∈ oddBox r n := hM a (Multiset.mem_cons_self a m)
      have hm : ∀ v ∈ m, v ∈ oddBox r n := fun v hv => hM v (Multiset.mem_cons_of_mem hv)
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih hm]
      have hterm : ∀ v ∈ oddBox r n,
          (a ::ₘ m).count v * v i = (if v = a then v i else 0) + m.count v * v i := by
        intro v _
        rw [Multiset.count_cons]
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (oddBox r n) a]
      simp [ha]
  rw [hmap s.1 hsub, s.2.2 i]

private lemma prod_vecWeight_diag {r n : ℕ} (t : ℝ) (s : DiagSet r n) :
    ∏ v ∈ oddBox r n, (vecWeight t v) ^ (s.1.count v) =
      Real.exp (-(r : ℝ) * t * (n : ℝ)) := by
  unfold vecWeight
  have hpow : ∀ v ∈ oddBox r n,
      Real.exp (-t * ∑ i : Fin r, (v i : ℝ)) ^ (s.1.count v) =
      Real.exp ((s.1.count v : ℝ) * (-t * ∑ i : Fin r, (v i : ℝ))) :=
    fun v _ => (Real.exp_nat_mul _ _).symm
  rw [Finset.prod_congr rfl hpow, ← Real.exp_sum]
  congr 1
  have hsum : ∑ v ∈ oddBox r n, (s.1.count v : ℝ) * (-t * ∑ i : Fin r, (v i : ℝ)) =
      -t * ∑ i : Fin r, ∑ v ∈ oddBox r n, ((s.1.count v * v i : ℕ) : ℝ) := by
    calc ∑ v ∈ oddBox r n, (s.1.count v : ℝ) * (-t * ∑ i : Fin r, (v i : ℝ))
        = ∑ v ∈ oddBox r n, ∑ i : Fin r, -t * ((s.1.count v * v i : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.mul_sum]
          have h1 : ∑ i : Fin r, ((s.1.count v * v i : ℕ) : ℝ) =
              (s.1.count v : ℝ) * ∑ i : Fin r, (v i : ℝ) := by
            simp_rw [Nat.cast_mul]; rw [← Finset.mul_sum]
          rw [h1]; ring
      _ = ∑ i : Fin r, ∑ v ∈ oddBox r n, -t * ((s.1.count v * v i : ℕ) : ℝ) :=
          Finset.sum_comm
      _ = -t * ∑ i : Fin r, ∑ v ∈ oddBox r n, ((s.1.count v * v i : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.mul_sum]
  rw [hsum]
  have hinner : ∀ i : Fin r, ∑ v ∈ oddBox r n, ((s.1.count v * v i : ℕ) : ℝ) = (n : ℝ) := by
    intro i
    rw [← Nat.cast_sum, sum_count_mul_coord s i]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma neg_log_one_sub_eq_tsum {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -Real.log (1 - x) = ∑' k : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) := by
  have habs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hneg := h.neg
  have hshift := hneg.tsum_eq
  rw [neg_neg] at hshift
  -- h : HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1)) (-Real.log (1 - x))
  exact h.tsum_eq.symm

private lemma sum_oddBox_vecWeight_pow {r n : ℕ} (t : ℝ) (k : ℕ) :
    ∑ v ∈ oddBox r n, (vecWeight t v) ^ (k + 1) =
      (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ r := by
  have hprod : ∀ v ∈ oddBox r n,
      (vecWeight t v) ^ (k + 1) =
      ∏ i : Fin r, Real.exp (-(((k : ℝ) + 1) * t) * (v i : ℝ)) := by
    intro v _
    unfold vecWeight
    rw [← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]
    push_cast; ring
  rw [Finset.sum_congr rfl hprod]
  have hpi2 : ∑ v ∈ oddBox r n, ∏ i : Fin r, Real.exp (-(((k : ℝ) + 1) * t) * (v i : ℝ)) =
      ∏ _i : Fin r, ∑ a ∈ oddSet n, Real.exp (-(((k : ℝ) + 1) * t) * (a : ℝ)) := by
    exact (Finset.prod_univ_sum (t := fun _ : Fin r => oddSet n)
      (f := fun (_ : Fin r) (a : ℕ) => Real.exp (-(((k : ℝ) + 1) * t) * (a : ℝ)))).symm
  rw [hpi2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [oddSet, Finset.sum_image]
  · apply Finset.sum_congr rfl; intro j _; push_cast; ring_nf
  · intro a _ b _ h; dsimp only at h; omega

private lemma sum_neg_log_oddBox_le {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    ∑ v ∈ oddBox r n, (-Real.log (1 - vecWeight t v)) ≤ eulerLog r t := by
  have hlog : ∀ v ∈ oddBox r n,
      -Real.log (1 - vecWeight t v) = ∑' k : ℕ, (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1) := by
    intro v hv
    exact neg_log_one_sub_eq_tsum (vecWeight_pos t v)
      (vecWeight_lt_one hr ht (oddBox_mem_odd hv))
  have hsum_v : ∀ v ∈ oddBox r n,
      Summable (fun k : ℕ => (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1)) := by
    intro v hv
    have habs : |vecWeight t v| < 1 := by
      rw [abs_of_pos (vecWeight_pos t v)]
      exact vecWeight_lt_one hr ht (oddBox_mem_odd hv)
    exact (Real.hasSum_pow_div_log_of_abs_lt_one habs).summable
  rw [Finset.sum_congr rfl hlog, ← Summable.tsum_finsetSum hsum_v]
  have hterm : ∀ k : ℕ,
      ∑ v ∈ oddBox r n, (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1) ≤
      1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r) := by
    intro k
    rw [← Finset.sum_div, sum_oddBox_vecWeight_pow]
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    rw [sum_odd_exp_eq hx n]
    have hle1 : 1 - Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t)) ≤ 1 := by
      linarith [Real.exp_pos (-2 * (n : ℝ) * (((k : ℝ) + 1) * t))]
    have hnn : 0 ≤ 1 - Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      have : 0 ≤ (n : ℝ) * (((k : ℝ) + 1) * t) := by positivity
      linarith
    have hs := two_sinh_pos hx
    have hdiv : (1 - Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t))) /
        (2 * Real.sinh (((k : ℝ) + 1) * t)) ≤ 1 / (2 * Real.sinh (((k : ℝ) + 1) * t)) :=
      div_le_div_of_nonneg_right hle1 hs.le
    have hpow := pow_le_pow_left₀ (div_nonneg hnn hs.le) hdiv r
    calc ((1 - Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t))) /
            (2 * Real.sinh (((k : ℝ) + 1) * t))) ^ r / ((k : ℝ) + 1)
        ≤ (1 / (2 * Real.sinh (((k : ℝ) + 1) * t))) ^ r / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ = 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r) := by
          rw [one_div_pow]; field_simp
  have hs_lhs : Summable (fun k : ℕ => ∑ v ∈ oddBox r n, (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1)) :=
    summable_sum (fun v hv => hsum_v v hv)
  exact hs_lhs.tsum_le_tsum hterm (eulerLog_summable hr ht)

private lemma diagonalCount_log_le {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) ≤ (r : ℝ) * t * (n : ℝ) + eulerLog r t := by
  have : Finite (DiagSet r n) := diagSet_finite hr
  let : Fintype (DiagSet r n) := Fintype.ofFinite (DiagSet r n)
  -- Injection from DiagSet r n into (oddBox r n → Fin (n + 1))
  let ι : DiagSet r n → (oddBox r n → Fin (n + 1)) :=
    fun s v => ⟨s.1.count v.1, count_lt_succ_of_diag hr s v.1⟩
  have hι : Function.Injective ι := by
    intro s1 s2 h
    ext v
    by_cases hv : v ∈ oddBox r n
    · exact congr_arg Fin.val (congr_fun h ⟨v, hv⟩)
    · have h1 : s1.1.count v = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => hv (vec_mem_oddBox_of_mem_diag hm))
      have h2 : s2.1.count v = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => hv (vec_mem_oddBox_of_mem_diag hm))
      omega
  have hcard : (OMA.S_mo_224253.diagonalCount r n : ℝ) * Real.exp (-(r : ℝ) * t * (n : ℝ)) ≤
      ∏ v ∈ oddBox r n, (1 - vecWeight t v)⁻¹ := by
    have hnat : OMA.S_mo_224253.diagonalCount r n = Fintype.card (DiagSet r n) :=
      Nat.card_eq_fintype_card
    rw [hnat]
    have hsum1 : (Fintype.card (DiagSet r n) : ℝ) * Real.exp (-(r : ℝ) * t * (n : ℝ)) =
        ∑ s : DiagSet r n, ∏ v : oddBox r n, (vecWeight t v.1) ^ ((ι s v : ℕ)) := by
      have hpt : ∀ s : DiagSet r n,
          ∏ v : oddBox r n, (vecWeight t v.1) ^ ((ι s v : ℕ)) =
          Real.exp (-(r : ℝ) * t * (n : ℝ)) := by
        intro s
        rw [← prod_vecWeight_diag t s]
        exact Finset.prod_coe_sort (oddBox r n) (fun v => (vecWeight t v) ^ (s.1.count v))
      simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum1]
    have hsum2 : ∑ s : DiagSet r n, ∏ v : oddBox r n, (vecWeight t v.1) ^ ((ι s v : ℕ)) ≤
        ∑ m : oddBox r n → Fin (n + 1), ∏ v : oddBox r n, (vecWeight t v.1) ^ ((m v : ℕ)) := by
      have himg := Finset.sum_image (f := fun m : oddBox r n → Fin (n + 1) =>
        ∏ v : oddBox r n, (vecWeight t v.1) ^ ((m v : ℕ)))
        (s := Finset.univ) (g := ι) (fun a _ b _ hab => hι hab)
      rw [← himg]
      apply Finset.sum_le_univ_sum_of_nonneg
      intro m
      exact Finset.prod_nonneg (fun v _ => pow_nonneg (vecWeight_pos t v.1).le _)
    have hprod : ∑ m : oddBox r n → Fin (n + 1), ∏ v : oddBox r n, (vecWeight t v.1) ^ ((m v : ℕ)) =
        ∏ v : oddBox r n, ∑ j : Fin (n + 1), (vecWeight t v.1) ^ (j : ℕ) :=
      (Fintype.prod_sum (fun (v : oddBox r n) (j : Fin (n + 1)) =>
        (vecWeight t v.1) ^ (j : ℕ))).symm
    have hgeom : ∏ v : oddBox r n, ∑ j : Fin (n + 1), (vecWeight t v.1) ^ (j : ℕ) ≤
        ∏ v ∈ oddBox r n, (1 - vecWeight t v)⁻¹ := by
      rw [← Finset.prod_coe_sort (oddBox r n) (fun v => (1 - vecWeight t v)⁻¹)]
      apply Finset.prod_le_prod
      · intro v _; exact Finset.sum_nonneg (fun j _ => pow_nonneg (vecWeight_pos t v.1).le _)
      · intro v _
        have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd v.2)
        have hnn := (vecWeight_pos t v.1).le
        rw [Fin.sum_univ_eq_sum_range (fun j => (vecWeight t v.1) ^ j)]
        exact ((hasSum_geometric_of_lt_one hnn hlt).summable.sum_le_tsum (Finset.range (n + 1))
          (fun j _ => pow_nonneg hnn j)).trans_eq (hasSum_geometric_of_lt_one hnn hlt).tsum_eq
    exact hsum2.trans (hprod.le.trans hgeom)
  have hpos : (0 : ℝ) < OMA.S_mo_224253.diagonalCount r n := by
    exact_mod_cast diagonalCount_pos (n := n) hr
  have hlog := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) hcard
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hlog_prod : Real.log (∏ v ∈ oddBox r n, (1 - vecWeight t v)⁻¹) =
      ∑ v ∈ oddBox r n, (-Real.log (1 - vecWeight t v)) := by
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl; intro v _
      rw [Real.log_inv]
    · intro v hv
      have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd hv)
      exact inv_ne_zero (sub_ne_zero.mpr hlt.ne')
  rw [hlog_prod] at hlog
  have hle := sum_neg_log_oddBox_le (n := n) hr ht
  linarith

/-! ### 4. Finite truncated geometric distribution & Chebyshev on a finite box -/

private noncomputable def finZ (q : ℝ) (L : ℕ) : ℝ :=
  ∑ j : Fin L, q ^ (j : ℕ)

private noncomputable def finMean (q : ℝ) (L : ℕ) : ℝ :=
  (∑ j : Fin L, (j : ℝ) * q ^ (j : ℕ)) / finZ q L

private noncomputable def finVar (q : ℝ) (L : ℕ) : ℝ :=
  (∑ j : Fin L, ((j : ℝ) - finMean q L) ^ 2 * q ^ (j : ℕ)) / finZ q L

private lemma finZ_pos {q : ℝ} (hq : 0 < q) {L : ℕ} (hL : 0 < L) : 0 < finZ q L := by
  unfold finZ
  have h0 : (0 : ℝ) < q ^ (⟨0, hL⟩ : Fin L).val := by simp
  exact h0.trans_le (Finset.single_le_sum (fun j _ => pow_nonneg hq.le _) (Finset.mem_univ (⟨0, hL⟩ : Fin L)))

private lemma tendsto_finZ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun L => finZ q L) atTop (𝓝 ((1 - q)⁻¹)) := by
  have h := (hasSum_geometric_of_lt_one hq0.le hq1).tendsto_sum_nat
  exact h.congr (fun L => (Fin.sum_univ_eq_sum_range (fun j => q ^ j) L).symm)

private lemma tendsto_finMean {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun L => finMean q L) atTop (𝓝 (q / (1 - q))) := by
  have hnum := (hasSum_nat_mul_pow hq0.le hq1).tendsto_sum_nat.congr
    (fun L => (Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * q ^ j) L).symm)
  have hden := tendsto_finZ hq0 hq1
  have h1q : (1 - q)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hq1.ne')
  have hdiv := hnum.div hden h1q
  have hval : (q / (1 - q) ^ 2) / (1 - q)⁻¹ = q / (1 - q) := by
    have : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp
  rwa [hval] at hdiv

private lemma tendsto_finVar {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun L => finVar q L) atTop (𝓝 (q / (1 - q) ^ 2)) := by
  have hsq := (hasSum_sq_mul_pow hq0.le hq1).tendsto_sum_nat.congr
    (fun L => (Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) ^ 2) * q ^ j) L).symm)
  have hden := tendsto_finZ hq0 hq1
  have hm := tendsto_finMean hq0 hq1
  have h1q : (1 - q)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hq1.ne')
  have hlim := (hsq.div hden h1q).sub (hm.pow 2)
  have hval : (q * (1 + q) / (1 - q) ^ 3) / (1 - q)⁻¹ - (q / (1 - q)) ^ 2 = q / (1 - q) ^ 2 := by
    have : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp; ring
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hZ : finZ q L ≠ 0 := (finZ_pos hq0 hL).ne'
  unfold finVar finMean
  have hexp : ∑ j : Fin L, ((j : ℝ) - (∑ k : Fin L, (k : ℝ) * q ^ (k : ℕ)) / finZ q L) ^ 2 *
      q ^ (j : ℕ) =
      (∑ j : Fin L, ((j : ℝ) ^ 2) * q ^ (j : ℕ)) -
      2 * ((∑ k : Fin L, (k : ℝ) * q ^ (k : ℕ)) / finZ q L) *
        (∑ j : Fin L, (j : ℝ) * q ^ (j : ℕ)) +
      ((∑ k : Fin L, (k : ℝ) * q ^ (k : ℕ)) / finZ q L) ^ 2 * finZ q L := by
    set μ := (∑ k : Fin L, (k : ℝ) * q ^ (k : ℕ)) / finZ q L
    have hpt : ∀ j : Fin L, ((j : ℝ) - μ) ^ 2 * q ^ (j : ℕ) =
        ((j : ℝ) ^ 2) * q ^ (j : ℕ) - 2 * μ * ((j : ℝ) * q ^ (j : ℕ)) + μ ^ 2 * q ^ (j : ℕ) :=
      fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hexp]
  dsimp only [Pi.div_apply]
  field_simp; ring

private lemma prod_prob_sum_one {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → ℝ) (hq : ∀ v, 0 < q v) {L : ℕ} (hL : 0 < L) :
    ∑ m : α → Fin L, ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) = 1 := by
  rw [← Fintype.prod_sum (fun v (j : Fin L) => q v ^ (j : ℕ) / finZ (q v) L)]
  apply Finset.prod_eq_one
  intro v _
  rw [← Finset.sum_div]
  exact div_self (finZ_pos (hq v) hL).ne'

private lemma prod_prob_sum_single {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → ℝ) (hq : ∀ v, 0 < q v) {L : ℕ} (hL : 0 < L) (u : α) (f : Fin L → ℝ) :
    ∑ m : α → Fin L, f (m u) * ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) =
      (∑ j : Fin L, f j * q u ^ (j : ℕ)) / finZ (q u) L := by
  let g : α → Fin L → ℝ := fun v j =>
    if v = u then f j * (q v ^ (j : ℕ) / finZ (q v) L) else q v ^ (j : ℕ) / finZ (q v) L
  have hpt : ∀ m : α → Fin L,
      f (m u) * ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) = ∏ v : α, g v (m v) := by
    intro m
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    simp only [g, ↓reduceIte, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro v hv
    have hne : v ≠ u := (Finset.mem_erase.mp hv).1
    simp [hne]
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
  have hrest : ∏ v ∈ Finset.univ.erase u, ∑ j : Fin L, g v j = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    have hne : v ≠ u := (Finset.mem_erase.mp hv).1
    simp only [g, hne, ↓reduceIte, ← Finset.sum_div]
    exact div_self (finZ_pos (hq v) hL).ne'
  rw [hrest, mul_one]
  simp only [g, ↓reduceIte, mul_div_assoc', ← Finset.sum_div]

private lemma prod_prob_sum_pair {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → ℝ) (hq : ∀ v, 0 < q v) {L : ℕ} (hL : 0 < L) {u w : α} (huw : u ≠ w)
    (fu fw : Fin L → ℝ) :
    ∑ m : α → Fin L, (fu (m u) * fw (m w)) * ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) =
      ((∑ j : Fin L, fu j * q u ^ (j : ℕ)) / finZ (q u) L) *
      ((∑ j : Fin L, fw j * q w ^ (j : ℕ)) / finZ (q w) L) := by
  let g : α → Fin L → ℝ := fun v j =>
    if v = u then fu j * (q v ^ (j : ℕ) / finZ (q v) L)
    else if v = w then fw j * (q v ^ (j : ℕ) / finZ (q v) L)
    else q v ^ (j : ℕ) / finZ (q v) L
  have hpt : ∀ m : α → Fin L,
      (fu (m u) * fw (m w)) * ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) = ∏ v : α, g v (m v) := by
    intro m
    have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ hw_mem,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ hw_mem]
    simp only [g, ↓reduceIte, huw.symm]
    have hrest : ∏ v ∈ (Finset.univ.erase u).erase w, (q v ^ (m v : ℕ) / finZ (q v) L) =
        ∏ v ∈ (Finset.univ.erase u).erase w,
          (if v = u then fu (m v) * (q v ^ (m v : ℕ) / finZ (q v) L)
           else if v = w then fw (m v) * (q v ^ (m v : ℕ) / finZ (q v) L)
           else q v ^ (m v : ℕ) / finZ (q v) L) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hne_w : v ≠ w := (Finset.mem_erase.mp hv).1
      have hne_u : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp [hne_u, hne_w]
    rw [hrest]; ring
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase _ _ hw_mem]
  have hrest : ∏ v ∈ (Finset.univ.erase u).erase w, ∑ j : Fin L, g v j = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    have hne_w : v ≠ w := (Finset.mem_erase.mp hv).1
    have hne_u : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp only [g, hne_u, hne_w, ↓reduceIte, ← Finset.sum_div]
    exact div_self (finZ_pos (hq v) hL).ne'
  rw [hrest, mul_one]
  simp only [g, ↓reduceIte, huw.symm, mul_div_assoc', ← Finset.sum_div]

private lemma prod_prob_sum_sq_central {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → ℝ) (hq : ∀ v, 0 < q v) {L : ℕ} (hL : 0 < L) (c : α → ℝ) :
    ∑ m : α → Fin L,
        (∑ v : α, c v * ((m v : ℝ) - finMean (q v) L)) ^ 2 *
        ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) =
      ∑ v : α, c v ^ 2 * finVar (q v) L := by
  have hexp : ∀ m : α → Fin L,
      (∑ v : α, c v * ((m v : ℝ) - finMean (q v) L)) ^ 2 *
        ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) =
      ∑ u : α, ∑ w : α,
        ((c u * ((m u : ℝ) - finMean (q u) L)) * (c w * ((m w : ℝ) - finMean (q w) L))) *
        ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) := by
    intro m
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]
  have hinner : ∀ w : α,
      ∑ m : α → Fin L,
        ((c u * ((m u : ℝ) - finMean (q u) L)) * (c w * ((m w : ℝ) - finMean (q w) L))) *
        ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) =
      if w = u then c u ^ 2 * finVar (q u) L else 0 := by
    intro w
    by_cases hwu : w = u
    · subst hwu
      simp only [↓reduceIte]
      have hcongr : ∀ m : α → Fin L,
          ((c w * ((m w : ℝ) - finMean (q w) L)) * (c w * ((m w : ℝ) - finMean (q w) L))) *
          ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) =
          (c w ^ 2 * ((m w : ℝ) - finMean (q w) L) ^ 2) *
          ∏ v : α, (q v ^ (m v : ℕ) / finZ (q v) L) := fun m => by ring
      simp_rw [hcongr]
      rw [prod_prob_sum_single q hq hL w (fun j => c w ^ 2 * ((j : ℝ) - finMean (q w) L) ^ 2)]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, mul_div_assoc]
      rfl
    · simp only [hwu, ↓reduceIte]
      rw [prod_prob_sum_pair q hq hL (Ne.symm hwu)
        (fun j => c u * ((j : ℝ) - finMean (q u) L))
        (fun j => c w * ((j : ℝ) - finMean (q w) L))]
      have hzero : ∑ j : Fin L, (c u * ((j : ℝ) - finMean (q u) L)) * q u ^ (j : ℕ) = 0 := by
        have hZ := (finZ_pos (hq u) hL).ne'
        have h1 : ∀ j : Fin L, (c u * ((j : ℝ) - finMean (q u) L)) * q u ^ (j : ℕ) =
            c u * ((j : ℝ) * q u ^ (j : ℕ)) - c u * finMean (q u) L * q u ^ (j : ℕ) :=
          fun j => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change c u * (∑ j : Fin L, (j : ℝ) * q u ^ (j : ℕ)) -
          c u * ((∑ j : Fin L, (j : ℝ) * q u ^ (j : ℕ)) / finZ (q u) L) * finZ (q u) L = 0
        field_simp; ring
      rw [hzero, zero_div, zero_mul]
  simp_rw [hinner]
  simp

/-! ### 5. Exact box mean, variance bound, and good-set weight -/

private noncomputable def boxMean (r n : ℕ) (t : ℝ) (i : Fin r) : ℝ :=
  ∑ v ∈ oddBox r n, (v i : ℝ) * (vecWeight t v / (1 - vecWeight t v))

private noncomputable def boxVar (r n : ℕ) (t : ℝ) (i : Fin r) : ℝ :=
  ∑ v ∈ oddBox r n, ((v i : ℝ) ^ 2) * (vecWeight t v / (1 - vecWeight t v) ^ 2)

private lemma boxMean_eq_tsum {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) (i : Fin r) :
    boxMean r n t i =
      ∑' k : ℕ,
        (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
        (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1) := by
  unfold boxMean
  have hsum_v : ∀ v ∈ oddBox r n, Summable (fun k : ℕ => (v i : ℝ) * (vecWeight t v) ^ (k + 1)) := by
    intro v hv
    have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd hv)
    have hpos := vecWeight_pos t v
    exact ((hasSum_geometric_of_lt_one hpos.le hlt).summable.mul_left ((v i : ℝ) * vecWeight t v)).congr
      (fun k => by rw [pow_succ']; ring)
  have hgeom' : ∀ v ∈ oddBox r n,
      (v i : ℝ) * (vecWeight t v / (1 - vecWeight t v)) =
      ∑' k : ℕ, (v i : ℝ) * (vecWeight t v) ^ (k + 1) := by
    intro v hv
    have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd hv)
    have hpos := vecWeight_pos t v
    have h : HasSum (fun k : ℕ => (v i : ℝ) * (vecWeight t v) ^ (k + 1))
        ((v i : ℝ) * vecWeight t v * (1 - vecWeight t v)⁻¹) :=
      ((hasSum_geometric_of_lt_one hpos.le hlt).mul_left ((v i : ℝ) * vecWeight t v)).congr_fun
        (fun k => by rw [pow_succ']; ring)
    rw [h.tsum_eq]; ring
  rw [Finset.sum_congr rfl hgeom', ← Summable.tsum_finsetSum hsum_v]
  apply tsum_congr; intro k
  let f1 (a : ℕ) : ℝ := (a : ℝ) * Real.exp (-(((k : ℝ) + 1) * t) * (a : ℝ))
  let f0 (a : ℕ) : ℝ := Real.exp (-(((k : ℝ) + 1) * t) * (a : ℝ))
  let F (j : Fin r) (a : ℕ) : ℝ := if j = i then f1 a else f0 a
  have hpt : ∀ v ∈ oddBox r n,
      (v i : ℝ) * (vecWeight t v) ^ (k + 1) = ∏ j : Fin r, F j (v j) := by
    intro v _
    unfold vecWeight
    rw [← Real.exp_nat_mul]
    have h1 : Real.exp ((k + 1 : ℕ) * (-t * ∑ j : Fin r, (v j : ℝ))) =
        ∏ j : Fin r, f0 (v j) := by
      dsimp only [f0]
      rw [← Real.exp_sum]
      congr 1; rw [← Finset.mul_sum]; push_cast; ring
    rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [F, f1, f0, ↓reduceIte, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [Finset.sum_congr rfl hpt, oddBox, ← Finset.prod_univ_sum]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ a ∈ oddSet n, F j a =
      (∑ a ∈ oddSet n, f0 a) ^ (r - 1) := by
    have hcongr : ∏ j ∈ Finset.univ.erase i, ∑ a ∈ oddSet n, F j a =
        ∏ _j ∈ Finset.univ.erase i, ∑ a ∈ oddSet n, f0 a := by
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [F, hne]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [hrest]
  simp only [F, ↓reduceIte]
  have himg1 : ∑ a ∈ oddSet n, f1 a =
      ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) := by
    rw [oddSet, Finset.sum_image (fun a _ b _ h => by omega)]
    apply Finset.sum_congr rfl; intro j _; dsimp [f1]; push_cast; ring_nf
  have himg0 : ∑ a ∈ oddSet n, f0 a =
      ∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) := by
    rw [oddSet, Finset.sum_image (fun a _ b _ h => by omega)]
    apply Finset.sum_congr rfl; intro j _; dsimp [f0]; push_cast; ring_nf
  rw [himg1, himg0]

private lemma boxMean_le_muInfty {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) (i : Fin r) :
    boxMean r n t i ≤ muInfty r t := by
  rw [boxMean_eq_tsum hr ht i]
  have hpt : ∀ k : ℕ,
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
      (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1) ≤
      2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1) := by
    intro k
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have h1 : ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) ≤
        2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2 := by
      rw [← tsum_odd_mul_exp hx]
      exact (summable_odd_mul_exp hx).sum_le_tsum (Finset.range n) (fun j _ => by positivity)
    have h0 : ∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) ≤
        (2 * Real.sinh (((k : ℝ) + 1) * t))⁻¹ := by
      rw [← tsum_odd_exp hx]
      exact (summable_odd_exp hx).sum_le_tsum (Finset.range n) (fun j _ => (Real.exp_pos _).le)
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) h0 (r - 1)
    have hr1 : r + 1 = 2 + (r - 1) := by omega
    calc _ ≤ (2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2) *
            ((2 * Real.sinh (((k : ℝ) + 1) * t))⁻¹) ^ (r - 1) :=
          mul_le_mul h1 hpow (pow_nonneg (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) _) (by
            have := two_sinh_pos hx; have := Real.cosh_pos (((k : ℝ) + 1) * t); positivity)
      _ = 2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1) := by
          rw [hr1, pow_add, inv_pow]; field_simp
  have hs_lhs : Summable (fun k : ℕ =>
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
      (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1)) :=
    Summable.of_nonneg_of_le (fun k => by
      exact mul_nonneg (Finset.sum_nonneg (fun j _ => by positivity))
        (pow_nonneg (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) _)) hpt (muInfty_summable hr ht)
  exact hs_lhs.tsum_le_tsum hpt (muInfty_summable hr ht)

private lemma boxMean_ge_muInfty {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t)
    (hsmall : (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t) ≤ 1) (i : Fin r) :
    (1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t)) *
      (1 - Real.exp (-2 * (n : ℝ) * t)) ^ (r - 1) * muInfty r t ≤ boxMean r n t i := by
  rw [boxMean_eq_tsum hr ht i]
  have h1_nn : 0 ≤ 1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t) := by linarith
  have h2_nn : 0 ≤ 1 - Real.exp (-2 * (n : ℝ) * t) := by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith
  have hpt : ∀ k : ℕ,
      (1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t)) *
        (1 - Real.exp (-2 * (n : ℝ) * t)) ^ (r - 1) *
        (2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1)) ≤
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
      (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1) := by
    intro k
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have hexp_le : Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t)) ≤ Real.exp (-2 * (n : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have : 0 ≤ (n : ℝ) * t := by positivity
      nlinarith
    have h1 := sum_odd_mul_exp_ge hx n
    have h1' : (1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t)) *
        (2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2) ≤
        ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) := by
      have hc : 0 ≤ 2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2 := by
        have := two_sinh_pos hx; have := Real.cosh_pos (((k : ℝ) + 1) * t); positivity
      have hsub : 1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t) ≤
          1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t)) := by nlinarith
      exact (mul_le_mul_of_nonneg_right hsub hc).trans h1
    have h0 : (1 - Real.exp (-2 * (n : ℝ) * t)) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ≤
        ∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) := by
      rw [sum_odd_exp_eq hx n]
      exact div_le_div_of_nonneg_right (by linarith) (two_sinh_pos hx).le
    have hpow := pow_le_pow_left₀ (div_nonneg h2_nn (two_sinh_pos hx).le) h0 (r - 1)
    have hr1 : r + 1 = 2 + (r - 1) := by omega
    calc (1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t)) *
          (1 - Real.exp (-2 * (n : ℝ) * t)) ^ (r - 1) *
          (2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1))
        = ((1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t)) *
            (2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2)) *
          ((1 - Real.exp (-2 * (n : ℝ) * t)) / (2 * Real.sinh (((k : ℝ) + 1) * t))) ^ (r - 1) := by
          rw [hr1, pow_add, div_pow]; field_simp
      _ ≤ _ := mul_le_mul h1' hpow (pow_nonneg (div_nonneg h2_nn (two_sinh_pos hx).le) _)
          (Finset.sum_nonneg (fun j _ => by positivity))
  have hs_rhs : Summable (fun k : ℕ =>
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
      (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1)) := by
    apply Summable.of_nonneg_of_le (fun k => by
      exact mul_nonneg (Finset.sum_nonneg (fun j _ => by positivity))
        (pow_nonneg (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) _))
    · intro k
      have hx : 0 < ((k : ℝ) + 1) * t := by positivity
      have h1 : ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) ≤
          2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2 := by
        rw [← tsum_odd_mul_exp hx]
        exact (summable_odd_mul_exp hx).sum_le_tsum (Finset.range n) (fun j _ => by positivity)
      have h0 : ∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) ≤
          (2 * Real.sinh (((k : ℝ) + 1) * t))⁻¹ := by
        rw [← tsum_odd_exp hx]
        exact (summable_odd_exp hx).sum_le_tsum (Finset.range n) (fun j _ => (Real.exp_pos _).le)
      have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) h0 (r - 1)
      have hr1 : r + 1 = 2 + (r - 1) := by omega
      calc _ ≤ (2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2) *
              ((2 * Real.sinh (((k : ℝ) + 1) * t))⁻¹) ^ (r - 1) :=
            mul_le_mul h1 hpow (pow_nonneg (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) _) (by
              have := two_sinh_pos hx; have := Real.cosh_pos (((k : ℝ) + 1) * t); positivity)
        _ = 2 * Real.cosh (((k : ℝ) + 1) * t) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ (r + 1) := by
            rw [hr1, pow_add, inv_pow]; field_simp
    · exact muInfty_summable hr ht
  have hs_lhs := (muInfty_summable hr ht).mul_left
    ((1 - (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t)) *
      (1 - Real.exp (-2 * (n : ℝ) * t)) ^ (r - 1))
  unfold muInfty
  rw [← tsum_mul_left]
  exact hs_lhs.tsum_le_tsum hpt hs_rhs

private lemma boxVar_le {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) (i : Fin r) :
    boxVar r n t i ≤
      (216 / (2 ^ (r - 1) * t ^ (r + 2))) * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1) := by
  unfold boxVar
  have hgeom : ∀ v ∈ oddBox r n,
      ((v i : ℝ) ^ 2) * (vecWeight t v / (1 - vecWeight t v) ^ 2) =
      ∑' k : ℕ, ((k : ℝ) + 1) * ((v i : ℝ) ^ 2) * (vecWeight t v) ^ (k + 1) := by
    intro v hv
    have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd hv)
    have hpos := vecWeight_pos t v
    have h1 := hasSum_nat_mul_pow hpos.le hlt
    have h0 := hasSum_geometric_of_lt_one hpos.le hlt
    have hsum : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ((v i : ℝ) ^ 2) * (vecWeight t v) ^ (k + 1))
        (((v i : ℝ) ^ 2) * vecWeight t v *
          (vecWeight t v / (1 - vecWeight t v) ^ 2 + (1 - vecWeight t v)⁻¹)) :=
      ((h1.add h0).mul_left (((v i : ℝ) ^ 2) * vecWeight t v)).congr_fun
        (fun k => by rw [pow_succ' (vecWeight t v)]; ring)
    rw [hsum.tsum_eq]
    have h1q : 1 - vecWeight t v ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp; ring
  have hsum_v : ∀ v ∈ oddBox r n,
      Summable (fun k : ℕ => ((k : ℝ) + 1) * ((v i : ℝ) ^ 2) * (vecWeight t v) ^ (k + 1)) := by
    intro v hv
    have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd hv)
    have hpos := vecWeight_pos t v
    have h1 := (hasSum_nat_mul_pow hpos.le hlt).summable
    have h0 := (hasSum_geometric_of_lt_one hpos.le hlt).summable
    exact ((h1.add h0).mul_left (((v i : ℝ) ^ 2) * vecWeight t v)).congr
      (fun k => by rw [pow_succ' (vecWeight t v)]; ring)
  rw [Finset.sum_congr rfl hgeom, ← Summable.tsum_finsetSum hsum_v, ← tsum_mul_left]
  have hs_lhs : Summable (fun k : ℕ =>
      ∑ v ∈ oddBox r n, ((k : ℝ) + 1) * ((v i : ℝ) ^ 2) * (vecWeight t v) ^ (k + 1)) :=
    summable_sum (fun v hv => hsum_v v hv)
  have hs_rhs := (weight_summable hr).mul_left (216 / (2 ^ (r - 1) * t ^ (r + 2)))
  apply hs_lhs.tsum_le_tsum _ hs_rhs
  intro k
  have hx : 0 < ((k : ℝ) + 1) * t := by positivity
  -- Factor the sum over oddBox r n
  let f2 (a : ℕ) : ℝ := ((a : ℝ) ^ 2) * Real.exp (-(((k : ℝ) + 1) * t) * (a : ℝ))
  let f0 (a : ℕ) : ℝ := Real.exp (-(((k : ℝ) + 1) * t) * (a : ℝ))
  let F (j : Fin r) (a : ℕ) : ℝ := if j = i then f2 a else f0 a
  have hfac : ∑ v ∈ oddBox r n, ((k : ℝ) + 1) * ((v i : ℝ) ^ 2) * (vecWeight t v) ^ (k + 1) =
      ((k : ℝ) + 1) *
      (∑ j ∈ Finset.range n, ((2 * (j : ℝ) + 1) ^ 2) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
      (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1) := by
    have hpt : ∀ v ∈ oddBox r n,
        ((k : ℝ) + 1) * ((v i : ℝ) ^ 2) * (vecWeight t v) ^ (k + 1) =
        ((k : ℝ) + 1) * ∏ j : Fin r, F j (v j) := by
      intro v _
      unfold vecWeight
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp ((k + 1 : ℕ) * (-t * ∑ j : Fin r, (v j : ℝ))) =
          ∏ j : Fin r, f0 (v j) := by
        dsimp only [f0]
        rw [← Real.exp_sum]; congr 1; rw [← Finset.mul_sum]; push_cast; ring
      rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [F, f2, f0, ↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i, (if j = i then f2 (v j) else f0 (v j)) =
          ∏ j ∈ Finset.univ.erase i, f0 (v j) := by
        apply Finset.prod_congr rfl; intro j hj; simp [(Finset.mem_erase.mp hj).1]
      rw [hrest]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, oddBox, ← Finset.prod_univ_sum,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, ∑ a ∈ oddSet n, F j a =
        (∑ a ∈ oddSet n, f0 a) ^ (r - 1) := by
      have hcongr : ∏ j ∈ Finset.univ.erase i, ∑ a ∈ oddSet n, F j a =
          ∏ _j ∈ Finset.univ.erase i, ∑ a ∈ oddSet n, f0 a := by
        apply Finset.prod_congr rfl; intro j hj; simp [F, (Finset.mem_erase.mp hj).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest]; simp only [F, ↓reduceIte]
    have himg2 : ∑ a ∈ oddSet n, f2 a =
        ∑ j ∈ Finset.range n, ((2 * (j : ℝ) + 1) ^ 2) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) := by
      rw [oddSet, Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl; intro j _; dsimp [f2]; push_cast; ring_nf
    have himg0 : ∑ a ∈ oddSet n, f0 a =
        ∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) := by
      rw [oddSet, Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl; intro j _; dsimp [f0]; push_cast; ring_nf
    rw [himg2, himg0, mul_assoc]
  rw [hfac]
  have h2 : ∑ j ∈ Finset.range n, ((2 * (j : ℝ) + 1) ^ 2) *
        Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) ≤ 216 / (((k : ℝ) + 1) * t) ^ 3 :=
    ((summable_odd_sq_exp hx).sum_le_tsum (Finset.range n) (fun j _ => by positivity)).trans
      (tsum_odd_sq_exp_le hx)
  have h0 : ∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1)) ≤
      (2 * (((k : ℝ) + 1) * t))⁻¹ := by
    have hts := ((summable_odd_exp hx).sum_le_tsum (Finset.range n) (fun j _ => (Real.exp_pos _).le)).trans_eq
      (tsum_odd_exp hx)
    have hsinh : 2 * (((k : ℝ) + 1) * t) ≤ 2 * Real.sinh (((k : ℝ) + 1) * t) := by
      linarith [Real.self_le_sinh_iff.mpr hx.le]
    exact hts.trans (inv_anti₀ (by positivity) hsinh)
  have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) h0 (r - 1)
  have hr2 : r + 2 = 3 + (r - 1) := by omega
  have hr1 : r + 1 = 2 + (r - 1) := by omega
  calc ((k : ℝ) + 1) *
        (∑ j ∈ Finset.range n, ((2 * (j : ℝ) + 1) ^ 2) * Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) *
        (∑ j ∈ Finset.range n, Real.exp (-(((k : ℝ) + 1) * t) * (2 * (j : ℝ) + 1))) ^ (r - 1)
      ≤ ((k : ℝ) + 1) * (216 / (((k : ℝ) + 1) * t) ^ 3) *
        ((2 * (((k : ℝ) + 1) * t))⁻¹) ^ (r - 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hpow
          (pow_nonneg (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) _) (by positivity)
    _ = 216 / (2 ^ (r - 1) * t ^ (r + 2)) * (1 / ((k : ℝ) + 1) ^ (r + 1)) := by
        rw [hr2, hr1, inv_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp

private lemma sum_neg_log_oddBox_ge {r n : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-2 * (n : ℝ) * t)) ^ r * eulerLog r t ≤
      ∑ v ∈ oddBox r n, (-Real.log (1 - vecWeight t v)) := by
  have hlog : ∀ v ∈ oddBox r n,
      -Real.log (1 - vecWeight t v) = ∑' k : ℕ, (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1) :=
    fun v hv => neg_log_one_sub_eq_tsum (vecWeight_pos t v)
      (vecWeight_lt_one hr ht (oddBox_mem_odd hv))
  have hsum_v : ∀ v ∈ oddBox r n,
      Summable (fun k : ℕ => (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1)) := by
    intro v hv
    have habs : |vecWeight t v| < 1 := by
      rw [abs_of_pos (vecWeight_pos t v)]
      exact vecWeight_lt_one hr ht (oddBox_mem_odd hv)
    exact (Real.hasSum_pow_div_log_of_abs_lt_one habs).summable
  rw [Finset.sum_congr rfl hlog, ← Summable.tsum_finsetSum hsum_v, eulerLog, ← tsum_mul_left]
  have hs_rhs : Summable (fun k : ℕ =>
      ∑ v ∈ oddBox r n, (vecWeight t v) ^ (k + 1) / ((k : ℝ) + 1)) :=
    summable_sum (fun v hv => hsum_v v hv)
  have hs_lhs := (eulerLog_summable hr ht).mul_left ((1 - Real.exp (-2 * (n : ℝ) * t)) ^ r)
  apply hs_lhs.tsum_le_tsum _ hs_rhs
  intro k
  rw [← Finset.sum_div, sum_oddBox_vecWeight_pow]
  have hx : 0 < ((k : ℝ) + 1) * t := by positivity
  rw [sum_odd_exp_eq hx n]
  have hnn : 0 ≤ 1 - Real.exp (-2 * (n : ℝ) * t) := by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith
  have hexp_le : Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t)) ≤ Real.exp (-2 * (n : ℝ) * t) := by
    apply Real.exp_le_exp.mpr
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have : 0 ≤ (n : ℝ) * t := by positivity
    nlinarith
  have hdiv : (1 - Real.exp (-2 * (n : ℝ) * t)) / (2 * Real.sinh (((k : ℝ) + 1) * t)) ≤
      (1 - Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t))) / (2 * Real.sinh (((k : ℝ) + 1) * t)) :=
    div_le_div_of_nonneg_right (by linarith) (two_sinh_pos hx).le
  have hpow := pow_le_pow_left₀ (div_nonneg hnn (two_sinh_pos hx).le) hdiv r
  calc (1 - Real.exp (-2 * (n : ℝ) * t)) ^ r *
        (1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r))
      = ((1 - Real.exp (-2 * (n : ℝ) * t)) / (2 * Real.sinh (((k : ℝ) + 1) * t))) ^ r /
        ((k : ℝ) + 1) := by rw [div_pow]; field_simp
    _ ≤ ((1 - Real.exp (-2 * (n : ℝ) * (((k : ℝ) + 1) * t))) /
          (2 * Real.sinh (((k : ℝ) + 1) * t))) ^ r / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hpow (by positivity)

/-! ### 6. Pigeonhole + Parity Padding Lower Bound -/

private lemma good_weight_ge {r n : ℕ} (hr : 0 < r) (hn : 3 ≤ n) {t Δ : ℝ} (ht : 0 < t)
    (hΔ : 0 < Δ) (hupper : ∀ i : Fin r, boxMean r n t i + Δ ≤ (n : ℝ) - 2)
    (hvar : ∑ i : Fin r, boxVar r n t i < Δ ^ 2 / 16) :
    let B := oddBox r n
    let G := Finset.univ.filter (fun m : B → Fin n =>
      ∀ i : Fin r, boxMean r n t i - Δ ≤ (∑ v : B, (m v : ℕ) * v.1 i : ℕ) ∧
        ∑ v : B, (m v : ℕ) * v.1 i ≤ n - 2)
    (1 / 2 : ℝ) * (∏ v ∈ B, (1 - vecWeight t v)⁻¹) ≤
      ∑ m ∈ G, ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := by
  intro B G
  let q : B → ℝ := fun v => vecWeight t v.1
  have hq0 : ∀ v : B, 0 < q v := fun v => vecWeight_pos t v.1
  have hq1 : ∀ v : B, q v < 1 := fun v => vecWeight_lt_one hr ht (oddBox_mem_odd v.2)
  let Z : ℝ := ∏ v : B, (1 - q v)⁻¹
  have hZ_eq : Z = ∏ v ∈ B, (1 - vecWeight t v)⁻¹ :=
    Finset.prod_coe_sort B (fun v => (1 - vecWeight t v)⁻¹)
  have hZ_pos : 0 < Z := Finset.prod_pos (fun v _ => inv_pos.mpr (sub_pos.mpr (hq1 v)))
  -- Limits as L → ∞
  have hZ_lim : Tendsto (fun L => ∏ v : B, finZ (q v) L) atTop (𝓝 Z) :=
    tendsto_finsetProd Finset.univ (fun v _ => tendsto_finZ (hq0 v) (hq1 v))
  have hmean_lim : ∀ i : Fin r,
      Tendsto (fun L => ∑ v : B, (v.1 i : ℝ) * finMean (q v) L) atTop (𝓝 (boxMean r n t i)) := by
    intro i
    have h1 := tendsto_finsetSum Finset.univ (fun v _ =>
      (tendsto_const_nhds (x := (v.1 i : ℝ))).mul (tendsto_finMean (hq0 v) (hq1 v)))
    convert h1 using 1
    congr 1
    unfold boxMean
    exact (Finset.sum_coe_sort B (fun v => (v i : ℝ) * (vecWeight t v / (1 - vecWeight t v)))).symm
  have hvar_lim : Tendsto (fun L => ∑ i : Fin r, ∑ v : B, ((v.1 i : ℝ) ^ 2) * finVar (q v) L)
      atTop (𝓝 (∑ i : Fin r, boxVar r n t i)) := by
    apply tendsto_finsetSum Finset.univ; intro i _
    have h1 := tendsto_finsetSum Finset.univ (fun v _ =>
      (tendsto_const_nhds (x := ((v.1 i : ℝ) ^ 2))).mul (tendsto_finVar (hq0 v) (hq1 v)))
    convert h1 using 1
    congr 1
    unfold boxVar
    exact (Finset.sum_coe_sort B (fun v => ((v i : ℝ) ^ 2) * (vecWeight t v / (1 - vecWeight t v) ^ 2))).symm
  -- Pick ONE large L ≥ n where all three are close to their limits
  have hevZ : ∀ᶠ L in atTop, (3 / 4 : ℝ) * Z < ∏ v : B, finZ (q v) L :=
    hZ_lim.eventually (Ioi_mem_nhds (by linarith))
  have hevM : ∀ᶠ L in atTop, ∀ i : Fin r,
      |∑ v : B, (v.1 i : ℝ) * finMean (q v) L - boxMean r n t i| < Δ / 2 := by
    rw [eventually_all]
    intro i
    exact (hmean_lim i).eventually (Metric.ball_mem_nhds _ (by linarith))
  have hevV : ∀ᶠ L in atTop,
      ∑ i : Fin r, ∑ v : B, ((v.1 i : ℝ) ^ 2) * finVar (q v) L < Δ ^ 2 / 16 :=
    hvar_lim.eventually (Iio_mem_nhds hvar)
  obtain ⟨L, hLn, hZL, hML, hVL⟩ :=
    ((eventually_ge_atTop n).and (hevZ.and (hevM.and hevV))).exists
  have hL_pos : 0 < L := by omega
  let ZL : ℝ := ∏ v : B, finZ (q v) L
  have hZL_pos : 0 < ZL := Finset.prod_pos (fun v _ => finZ_pos (hq0 v) hL_pos)
  let pL : (B → Fin L) → ℝ := fun m => ∏ v : B, (q v ^ (m v : ℕ) / finZ (q v) L)
  have hpL_nn : ∀ m, 0 ≤ pL m := fun m =>
    Finset.prod_nonneg (fun v _ => div_nonneg (pow_nonneg (hq0 v).le _) (finZ_pos (hq0 v) hL_pos).le)
  have hpL_eq : ∀ m, pL m = (∏ v : B, q v ^ (m v : ℕ)) / ZL := by
    intro m; unfold pL ZL; rw [Finset.prod_div_distrib]
  -- Good subset goodL of (B → Fin L)
  let goodL := Finset.univ.filter (fun m : B → Fin L =>
    ∀ i : Fin r, |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))| ≤ Δ / 2)
  -- Chebyshev + union bound on (B → Fin L)
  have hbad : ∑ m ∈ Finset.univ \ goodL, pL m ≤ 1 / 4 := by
    have hsub : Finset.univ \ goodL ⊆ Finset.univ.biUnion (fun i : Fin r =>
        Finset.univ.filter (fun m : B → Fin L =>
          Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|)) := by
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_filter] at hm
      push Not at hm
      obtain ⟨i, hi⟩ := hm.2 (Finset.mem_univ m)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hi⟩⟩
    have hbi : ∀ S : Finset (Fin r),
        ∑ m ∈ S.biUnion (fun i : Fin r =>
          Finset.univ.filter (fun m : B → Fin L =>
            Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|)), pL m ≤
        ∑ i ∈ S, ∑ m ∈ Finset.univ.filter (fun m : B → Fin L =>
          Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|), pL m := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter
          (s₁ := Finset.univ.filter (fun m : B → Fin L =>
            Δ / 2 < |(∑ v : B, (v.1 a : ℝ) * ((m v : ℝ) - finMean (q v) L))|))
          (s₂ := S.biUnion (fun i : Fin r =>
            Finset.univ.filter (fun m : B → Fin L =>
              Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|)))
          (f := pL)
        have hinter : 0 ≤ ∑ m ∈ (Finset.univ.filter (fun m : B → Fin L =>
            Δ / 2 < |(∑ v : B, (v.1 a : ℝ) * ((m v : ℝ) - finMean (q v) L))|)) ∩
            S.biUnion (fun i : Fin r =>
              Finset.univ.filter (fun m : B → Fin L =>
                Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|)), pL m :=
          Finset.sum_nonneg (fun m _ => hpL_nn m)
        linarith
    calc ∑ m ∈ Finset.univ \ goodL, pL m
        ≤ ∑ m ∈ Finset.univ.biUnion (fun i : Fin r =>
            Finset.univ.filter (fun m : B → Fin L =>
              Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|)), pL m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hpL_nn m)
      _ ≤ ∑ i : Fin r, ∑ m ∈ Finset.univ.filter (fun m : B → Fin L =>
            Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|), pL m :=
          hbi Finset.univ
      _ ≤ ∑ i : Fin r, (∑ v : B, ((v.1 i : ℝ) ^ 2) * finVar (q v) L) / (Δ / 2) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          have hcheb : (Δ / 2) ^ 2 * ∑ m ∈ Finset.univ.filter (fun m : B → Fin L =>
                Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|), pL m ≤
              ∑ m : B → Fin L, (∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L)) ^ 2 * pL m := by
            rw [Finset.mul_sum]
            calc ∑ m ∈ Finset.univ.filter (fun m : B → Fin L =>
                    Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|),
                    (Δ / 2) ^ 2 * pL m
                ≤ ∑ m ∈ Finset.univ.filter (fun m : B → Fin L =>
                    Δ / 2 < |(∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L))|),
                    (∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L)) ^ 2 * pL m := by
                  apply Finset.sum_le_sum; intro m hm
                  have hlt := (Finset.mem_filter.mp hm).2
                  have hsq : (Δ / 2) ^ 2 ≤ (∑ v : B, (v.1 i : ℝ) * ((m v : ℝ) - finMean (q v) L)) ^ 2 :=
                    (pow_le_pow_left₀ (by linarith) hlt.le 2).trans_eq (sq_abs _)
                  exact mul_le_mul_of_nonneg_right hsq (hpL_nn m)
              _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun m => mul_nonneg (sq_nonneg _) (hpL_nn m))
          rw [prod_prob_sum_sq_central q hq0 hL_pos (fun v => (v.1 i : ℝ))] at hcheb
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ = (∑ i : Fin r, ∑ v : B, ((v.1 i : ℝ) ^ 2) * finVar (q v) L) / (Δ / 2) ^ 2 := by
          rw [← Finset.sum_div]
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hGL_prob : (3 / 4 : ℝ) ≤ ∑ m ∈ goodL, pL m := by
    have hcompl : Finset.univ \ goodL = goodLᶜ := by ext m; simp
    have hsum1 : ∑ m ∈ goodL, pL m + ∑ m ∈ Finset.univ \ goodL, pL m = 1 := by
      rw [hcompl, Finset.sum_add_sum_compl, prod_prob_sum_one q hq0 hL_pos]
    linarith
  have hGL_wt : (1 / 2 : ℝ) * Z ≤ ∑ m ∈ goodL, ∏ v : B, q v ^ (m v : ℕ) := by
    have h1 : (3 / 4 : ℝ) * ZL ≤ ∑ m ∈ goodL, ∏ v : B, q v ^ (m v : ℕ) := by
      have heq : ∑ m ∈ goodL, pL m = (∑ m ∈ goodL, ∏ v : B, q v ^ (m v : ℕ)) / ZL := by
        simp_rw [hpL_eq, ← Finset.sum_div]
      rw [heq, le_div_iff₀ hZL_pos] at hGL_prob
      linarith
    nlinarith
  -- Inject goodL into G (since every m ∈ goodL has m v < n)
  have hm_lt : ∀ m ∈ goodL, ∀ v : B, (m v : ℕ) < n := by
    intro m hm v
    let i0 : Fin r := ⟨0, hr⟩
    have h1 := (Finset.mem_filter.mp hm).2 i0
    have h2 := hML i0
    have h3 := hupper i0
    have hsum_eq : ∑ u : B, (u.1 i0 : ℝ) * ((m u : ℝ) - finMean (q u) L) =
        (∑ u : B, (u.1 i0 : ℝ) * (m u : ℝ)) - ∑ u : B, (u.1 i0 : ℝ) * finMean (q u) L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsum_eq] at h1
    have hle_n : (∑ u : B, (u.1 i0 : ℝ) * (m u : ℝ)) ≤ (n : ℝ) - 2 := by
      have h1' := (abs_le.mp h1).2
      have h2' := (abs_lt.mp h2).2
      linarith
    have hv1 : (1 : ℝ) ≤ (v.1 i0 : ℝ) := by
      rcases oddBox_mem_odd v.2 i0 with ⟨k, hk⟩
      exact_mod_cast (show 1 ≤ v.1 i0 by omega)
    have hsingle : (m v : ℝ) ≤ ∑ u : B, (u.1 i0 : ℝ) * (m u : ℝ) := by
      have hmv : (m v : ℝ) ≤ (v.1 i0 : ℝ) * (m v : ℝ) := by nlinarith
      exact hmv.trans (Finset.single_le_sum (f := fun u : B => (u.1 i0 : ℝ) * (m u : ℝ))
        (fun u _ => by positivity) (Finset.mem_univ v))
    have hlt_real : (m v : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hlt_real
  -- Map goodL into G via m ↦ (fun v => ⟨m v, ...⟩)
  let emb : (B → Fin n) → (B → Fin L) := fun m v => ⟨(m v : ℕ), lt_of_lt_of_le (m v).2 hLn⟩
  have hemb_inj : Function.Injective emb := by
    intro m1 m2 h
    funext v
    have hv : (emb m1 v : ℕ) = (emb m2 v : ℕ) := congr_arg Fin.val (congr_fun h v)
    exact Fin.ext hv
  have hGL_sub : goodL ⊆ G.image emb := by
    intro m hm
    let m' : B → Fin n := fun v => ⟨(m v : ℕ), hm_lt m hm v⟩
    refine Finset.mem_image.mpr ⟨m', ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ m', fun i => ?_⟩
      have h1 := (Finset.mem_filter.mp hm).2 i
      have h2 := hML i
      have h3 := hupper i
      have hsum_eq : ∑ u : B, (u.1 i : ℝ) * ((m u : ℝ) - finMean (q u) L) =
          ((∑ u : B, (m' u : ℕ) * u.1 i : ℕ) : ℝ) - ∑ u : B, (u.1 i : ℝ) * finMean (q u) L := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        push_cast
        apply Finset.sum_congr rfl; intro u _; dsimp [m']; ring
      rw [hsum_eq] at h1
      have h1_lo := (abs_le.mp h1).1
      have h1_hi := (abs_le.mp h1).2
      have h2_lo := (abs_lt.mp h2).1
      have h2_hi := (abs_lt.mp h2).2
      constructor
      · linarith
      · have hle_real : ((∑ u : B, (m' u : ℕ) * u.1 i : ℕ) : ℝ) ≤ (n : ℝ) - 2 := by linarith
        have h2eq : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        rw [h2eq] at hle_real
        exact_mod_cast hle_real
    · ext v; rfl
  have hsum_le : ∑ m ∈ goodL, ∏ v : B, q v ^ (m v : ℕ) ≤
      ∑ m ∈ G, ∏ v : B, q v ^ (m v : ℕ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : B → Fin L => ∏ v : B, q v ^ (m v : ℕ))
      hGL_sub (fun m _ _ => Finset.prod_nonneg (fun v _ => pow_nonneg (hq0 v).le _))
    rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)] at h1
    exact h1
  rw [← hZ_eq]
  exact hGL_wt.trans hsum_le

private lemma diagonalCount_ge_of_good_weight {r n : ℕ} (hr : 0 < r) (hn : 3 ≤ n)
    {t lower : ℝ} (ht : 0 < t) {Z : ℝ} (hZ : 0 < Z)
    (hgood :
      let B := oddBox r n
      let G := Finset.univ.filter (fun m : B → Fin n =>
        ∀ i : Fin r, lower ≤ (∑ v : B, (m v : ℕ) * v.1 i : ℕ) ∧
          ∑ v : B, (m v : ℕ) * v.1 i ≤ n - 2)
      (1 / 2 : ℝ) * Z ≤ ∑ m ∈ G, ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ)) :
    (Z / (2 * (n : ℝ) ^ r)) * Real.exp ((r : ℝ) * t * lower) ≤
      (OMA.S_mo_224253.diagonalCount r n : ℝ) := by
  let B := oddBox r n
  let G := Finset.univ.filter (fun m : B → Fin n =>
    ∀ i : Fin r, lower ≤ (∑ v : B, (m v : ℕ) * v.1 i : ℕ) ∧
      ∑ v : B, (m v : ℕ) * v.1 i ≤ n - 2)
  change (1 / 2 : ℝ) * Z ≤ ∑ m ∈ G, ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) at hgood
  let target : (B → Fin n) → (Fin r → ℕ) := fun m i => ∑ v : B, (m v : ℕ) * v.1 i
  let T : Finset (Fin r → ℕ) := G.image target
  have hT_sub : T ⊆ Fintype.piFinset (fun _ : Fin r => Finset.range n) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hle := ((Finset.mem_filter.mp hm).2 i).2
    refine Finset.mem_range.mpr ?_
    change ∑ v : B, (m v : ℕ) * v.1 i < n
    omega
  have hT_card : (T.card : ℝ) ≤ (n : ℝ) ^ r := by
    have h1 : T.card ≤ (Fintype.piFinset (fun _ : Fin r => Finset.range n)).card :=
      Finset.card_le_card hT_sub
    rw [Fintype.card_piFinset] at h1
    simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  -- Partition G by target
  have hpart : ∑ m ∈ G, ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) =
      ∑ s ∈ T, ∑ m ∈ G.filter (fun m => target m = s), ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem target hm)]
  have hT_nonempty : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hpart
    linarith
  obtain ⟨s, hsT, hmax⟩ := Finset.exists_max_image T
    (fun s => ∑ m ∈ G.filter (fun m => target m = s), ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ))
    hT_nonempty
  have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast hT_nonempty.card_pos
  have hfiber_wt : Z / (2 * (n : ℝ) ^ r) ≤
      ∑ m ∈ G.filter (fun m => target m = s), ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := by
    have hsum_le : ∑ s' ∈ T, ∑ m ∈ G.filter (fun m => target m = s'),
          ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) ≤
        (T.card : ℝ) * ∑ m ∈ G.filter (fun m => target m = s),
          ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := by
      calc _ ≤ ∑ _s' ∈ T, ∑ m ∈ G.filter (fun m => target m = s),
              ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := Finset.sum_le_sum hmax
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (1 / 2 : ℝ) * Z ≤ (T.card : ℝ) *
        ∑ m ∈ G.filter (fun m => target m = s), ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := by
      linarith
    have h2 : Z / (2 * (T.card : ℝ)) ≤
        ∑ m ∈ G.filter (fun m => target m = s), ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : Z / (2 * (n : ℝ) ^ r) ≤ Z / (2 * (T.card : ℝ)) :=
      div_le_div_of_nonneg_left hZ.le (by positivity) (by linarith)
    exact h3.trans h2
  -- Every m in the fiber has the same weight exp(-t * ∑ i, s i)
  let Gs := G.filter (fun m => target m = s)
  have hconst_wt : ∀ m ∈ Gs,
      ∏ v : B, (vecWeight t v.1) ^ (m v : ℕ) = Real.exp (-t * ∑ i : Fin r, (s i : ℝ)) := by
    intro m hm
    have hts : target m = s := (Finset.mem_filter.mp hm).2
    unfold vecWeight
    have hpow : ∀ v : B, Real.exp (-t * ∑ i : Fin r, (v.1 i : ℝ)) ^ (m v : ℕ) =
        Real.exp ((m v : ℝ) * (-t * ∑ i : Fin r, (v.1 i : ℝ))) :=
      fun v => (Real.exp_nat_mul _ _).symm
    simp_rw [hpow]
    rw [← Real.exp_sum]
    congr 1
    calc ∑ v : B, (m v : ℝ) * (-t * ∑ i : Fin r, (v.1 i : ℝ))
        = ∑ v : B, ∑ i : Fin r, -t * (((m v : ℕ) * v.1 i : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.mul_sum]
          have h1 : ∑ i : Fin r, (((m v : ℕ) * v.1 i : ℕ) : ℝ) = (m v : ℝ) * ∑ i : Fin r, (v.1 i : ℝ) := by
            simp_rw [Nat.cast_mul]; rw [← Finset.mul_sum]
          rw [h1]; ring
      _ = ∑ i : Fin r, ∑ v : B, -t * (((m v : ℕ) * v.1 i : ℕ) : ℝ) := Finset.sum_comm
      _ = -t * ∑ i : Fin r, (s i : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.mul_sum, ← Nat.cast_sum]
          have hi : ∑ v : B, (m v : ℕ) * v.1 i = s i := congr_fun hts i
          rw [hi]
  rw [Finset.sum_congr rfl hconst_wt, Finset.sum_const, nsmul_eq_mul] at hfiber_wt
  -- Extract properties of s from a witness m0 ∈ G
  obtain ⟨m0, hm0G, hm0s⟩ := Finset.mem_image.mp hsT
  have hs_lo : ∀ i : Fin r, lower ≤ (s i : ℝ) := by
    intro i; rw [← hm0s]; exact ((Finset.mem_filter.mp hm0G).2 i).1
  have hs_hi : ∀ i : Fin r, s i ≤ n - 2 := by
    intro i; rw [← hm0s]; exact ((Finset.mem_filter.mp hm0G).2 i).2
  -- All s i have the same parity as ∑ v : B, (m0 v : ℕ)
  have hs_parity : ∀ i : Fin r, s i % 2 = (∑ v : B, (m0 v : ℕ)) % 2 := by
    intro i
    rw [← hm0s]
    dsimp [target]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl; intro v _
    rcases oddBox_mem_odd v.2 i with ⟨k, hk⟩
    rw [hk, Nat.mul_mod]
    have : (2 * k + 1) % 2 = 1 := by omega
    rw [this, mul_one, Nat.mod_mod]
  -- Construct parity padding multiset
  let i0 : Fin r := ⟨0, hr⟩
  let pad : Multiset (Fin r → ℕ) :=
    if Odd (n - s i0) then
      {fun i => n - s i}
    else
      {fun _ => 1, fun i => n - s i - 1}
  have hpad_odd : ∀ v ∈ pad, ∀ i : Fin r, Odd (v i) := by
    intro v hv i
    have hsame : (n - s i) % 2 = (n - s i0) % 2 := by
      have h1 := hs_parity i
      have h0 := hs_parity i0
      have hi := hs_hi i
      have hi0 := hs_hi i0
      omega
    dsimp [pad] at hv
    split_ifs at hv with hodd
    · rw [Multiset.mem_singleton] at hv; subst hv
      rw [Nat.odd_iff] at hodd ⊢; dsimp only; omega
    · simp only [Multiset.mem_cons, Multiset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, rfl⟩
      · rw [Nat.odd_iff] at hodd ⊢
        have hi := hs_hi i
        dsimp only; omega
  have hpad_sum : ∀ i : Fin r, (pad.map (fun v => v i)).sum = n - s i := by
    intro i
    have hi := hs_hi i
    dsimp [pad]
    split_ifs <;> simp
    omega
  -- Inject Gs into DiagSet r n
  let inj : (m : B → Fin n) → m ∈ Gs → DiagSet r n := fun m hm =>
    ⟨(∑ v : B, Multiset.replicate (m v : ℕ) v.1) + pad,
     ⟨by
        intro w hw i
        rw [Multiset.mem_add] at hw
        rcases hw with hw | hw
        · rw [Multiset.mem_sum] at hw
          rcases hw with ⟨v, _, hv⟩
          rw [Multiset.mem_replicate] at hv
          rw [hv.2]
          exact oddBox_mem_odd v.2 i
        · exact hpad_odd w hw i,
      by
        intro i
        rw [Multiset.map_add, Multiset.sum_add, hpad_sum i]
        have hsum_m : ((∑ v : B, Multiset.replicate (m v : ℕ) v.1).map (fun w => w i)).sum = s i := by
          have haux : ∀ S : Finset B,
              ((∑ v ∈ S, Multiset.replicate (m v : ℕ) v.1).map (fun w => w i)).sum =
              ∑ v ∈ S, (m v : ℕ) * v.1 i := by
            intro S
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a S ha ih =>
              rw [Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih,
                Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, Finset.sum_cons]
          rw [haux Finset.univ]
          exact congr_fun (Finset.mem_filter.mp hm).2 i
        rw [hsum_m]
        have hi := hs_hi i
        omega⟩⟩
  have hinj : Function.Injective (fun x : Gs => inj x.1 x.2) := by
    intro ⟨m1, hm1⟩ ⟨m2, hm2⟩ h
    have hval : (∑ v : B, Multiset.replicate (m1 v : ℕ) v.1) + pad =
        (∑ v : B, Multiset.replicate (m2 v : ℕ) v.1) + pad := congr_arg Subtype.val h
    have hcancel := add_right_cancel hval
    ext v
    have hc1 : (∑ u : B, Multiset.replicate (m1 u : ℕ) u.1).count v.1 = (m1 v : ℕ) := by
      rw [Multiset.count_sum']
      have hpt : ∀ u : B, (Multiset.replicate (m1 u : ℕ) u.1).count v.1 =
          if u = v then (m1 v : ℕ) else 0 := by
        intro u
        rw [Multiset.count_replicate]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
          simp [huv, hne]
      simp [hpt]
    have hc2 : (∑ u : B, Multiset.replicate (m2 u : ℕ) u.1).count v.1 = (m2 v : ℕ) := by
      rw [Multiset.count_sum']
      have hpt : ∀ u : B, (Multiset.replicate (m2 u : ℕ) u.1).count v.1 =
          if u = v then (m2 v : ℕ) else 0 := by
        intro u
        rw [Multiset.count_replicate]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
          simp [huv, hne]
      simp [hpt]
    have hcnt := congr_arg (fun s => Multiset.count v.1 s) hcancel
    rw [hc1, hc2] at hcnt
    exact hcnt
  have : Finite (DiagSet r n) := diagSet_finite hr
  let : Fintype (DiagSet r n) := Fintype.ofFinite (DiagSet r n)
  have hcard_le : Gs.card ≤ OMA.S_mo_224253.diagonalCount r n := by
    rw [OMA.S_mo_224253.diagonalCount, Nat.card_eq_fintype_card]
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe] using this
  have hcard_real : (Gs.card : ℝ) ≤ (OMA.S_mo_224253.diagonalCount r n : ℝ) := by
    exact_mod_cast hcard_le
  -- Finish the exponential bound
  have hsum_lo : (r : ℝ) * lower ≤ ∑ i : Fin r, (s i : ℝ) := by
    calc (r : ℝ) * lower = ∑ _i : Fin r, lower := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin r, (s i : ℝ) := Finset.sum_le_sum (fun i _ => hs_lo i)
  have hexp_le : Real.exp ((r : ℝ) * t * lower) ≤ Real.exp (t * ∑ i : Fin r, (s i : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hgs_ge : (Z / (2 * (n : ℝ) ^ r)) * Real.exp (t * ∑ i : Fin r, (s i : ℝ)) ≤ (Gs.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hfiber_wt (Real.exp_pos (t * ∑ i : Fin r, (s i : ℝ))).le
    have hcan : Real.exp (-t * ∑ i : Fin r, (s i : ℝ)) * Real.exp (t * ∑ i : Fin r, (s i : ℝ)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    linarith [show (Gs.card : ℝ) * Real.exp (-t * ∑ i : Fin r, (s i : ℝ)) *
        Real.exp (t * ∑ i : Fin r, (s i : ℝ)) = (Gs.card : ℝ) by rw [mul_assoc, hcan, mul_one]]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans (hgs_ge.trans hcard_real)

/-! ### 7. Asymptotic assembly -/

private lemma amplitude_pos {r : ℕ} (hr : 0 < r) : 0 < amplitude r :=
  Real.rpow_pos_of_pos (OMA.R_mo_224253_R1.coefficient_pos hr) _

private lemma amplitude_pow_succ {r : ℕ} (hr : 0 < r) :
    amplitude r ^ (r + 1) = OMA.S_mo_224253.coefficient r := by
  unfold amplitude
  rw [← Real.rpow_mul_natCast (OMA.R_mo_224253_R1.coefficient_pos hr).le, Nat.cast_add, Nat.cast_one]
  have he : (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = 1 := by field_simp
  rw [he, Real.rpow_one]

private lemma temperature_mul_n {r n : ℕ} (hn : 1 ≤ n) :
    temperature r n * (n : ℝ) = amplitude r * scale r n := by
  unfold temperature scale
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (1 : ℝ) - 1 / ((r : ℝ) + 1) = (r : ℝ) / ((r : ℝ) + 1) := by field_simp; ring
  rw [div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  calc (n : ℝ) / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
      = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / ((r : ℝ) + 1)) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := (Real.rpow_sub hn' _ _).symm
    _ = (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) + 1)) := by rw [he]

private lemma tendsto_alpha_temp {r : ℕ} (hr : 0 < r) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => α * temperature r n) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_rpow_atTop (show 0 < 1 / ((r : ℝ) + 1) by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have h0 : Tendsto (fun n : ℕ => α * amplitude r * ((n : ℝ) ^ (1 / ((r : ℝ) + 1)))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := α * amplitude r)).mul h.inv_tendsto_atTop
    exact h0.congr (fun n => by unfold temperature; ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos hα (div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _))

private lemma tendsto_scale_atTop {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => scale r n) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < (r : ℝ) / (r + 1) by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma tendsto_eulerLog_alpha {r : ℕ} (hr : 0 < r) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => eulerLog r (α * temperature r n) / scale r n)
      atTop (𝓝 (amplitude r / α ^ r)) := by
  have h := ((OMA.R_mo_224253_R1.eulerLog_leading hr).comp (tendsto_alpha_temp hr hα)).div_const
    ((α * amplitude r) ^ r)
  have hc : OMA.S_mo_224253.coefficient r / (α * amplitude r) ^ r = amplitude r / α ^ r := by
    have hp := amplitude_pow_succ hr
    have ha := (amplitude_pos hr).ne'
    have hα' := hα.ne'
    rw [← hp, pow_succ, mul_pow]
    field_simp
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := (amplitude_pos hr).ne'
  have hα' := hα.ne'
  have he : (1 / ((r : ℝ) + 1)) * (r : ℝ) = (r : ℝ) / ((r : ℝ) + 1) := by ring
  change ((α * temperature r n) ^ r * eulerLog r (α * temperature r n)) / (α * amplitude r) ^ r =
    eulerLog r (α * temperature r n) / scale r n
  dsimp only [temperature, scale]
  rw [mul_div_assoc', div_pow, ← Real.rpow_mul_natCast hn'.le, he]
  field_simp

private lemma tendsto_muInfty_alpha {r : ℕ} (hr : 0 < r) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => muInfty r (α * temperature r n) / (n : ℝ))
      atTop (𝓝 (1 / α ^ (r + 1))) := by
  have h := ((muInfty_leading hr).comp (tendsto_alpha_temp hr hα)).div_const
    ((α * amplitude r) ^ (r + 1))
  have hc : OMA.S_mo_224253.coefficient r / (α * amplitude r) ^ (r + 1) = 1 / α ^ (r + 1) := by
    have hp := amplitude_pow_succ hr
    have ha := (amplitude_pos hr).ne'
    have hα' := hα.ne'
    rw [← hp, mul_pow]
    field_simp
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := (amplitude_pos hr).ne'
  have hα' := hα.ne'
  have he : (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = 1 := by field_simp
  change ((α * temperature r n) ^ (r + 1) * muInfty r (α * temperature r n)) /
      (α * amplitude r) ^ (r + 1) =
    muInfty r (α * temperature r n) / (n : ℝ)
  dsimp only [temperature]
  rw [mul_div_assoc', div_pow, ← Real.rpow_mul_natCast hn'.le, Nat.cast_add, Nat.cast_one, he,
    Real.rpow_one]
  field_simp

private lemma tendsto_log_div_scale {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ) ^ r) / scale r n) atTop (𝓝 0) := by
  have hlog_n : Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale r n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show 0 < (r : ℝ) / (r + 1) by positivity)).tendsto_div_nhds_zero
    exact h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst : Tendsto (fun n : ℕ => Real.log 2 / scale r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_scale_atTop hr)
  have hsum := hconst.add (hlog_n.const_mul (r : ℝ))
  rw [mul_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul two_ne_zero (pow_pos hn' r).ne', Real.log_pow]
  ring

private lemma tendsto_poly_exp_neg_scale {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * Real.exp (-c * scale r n)) atTop (𝓝 0) := by
  -- Use x^k * exp(-x) → 0 with k = r + 2 and x = c * scale r n
  have hexp := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (r + 2)).comp
    ((tendsto_scale_atTop hr).const_mul_atTop hc)
  apply squeeze_zero_norm' (a := fun n : ℕ =>
      (3 / c ^ (r + 2)) * ((c * scale r n) ^ (r + 2) * Real.exp (-(c * scale r n))))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hscale_ge : (n : ℝ) ≤ scale r n ^ (r + 2) := by
      unfold scale
      rw [← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ n)]
      have hexp_ge : (1 : ℝ) ≤ (r : ℝ) / (r + 1) * ((r + 2 : ℕ) : ℝ) := by
        push_cast
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      simpa using Real.rpow_le_rpow_of_exponent_le hn' hexp_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith
    have h3 : (2 * (n : ℝ) + 1) * Real.exp (-c * scale r n) ≤
        (3 / c ^ (r + 2)) * ((c * scale r n) ^ (r + 2) * Real.exp (-(c * scale r n))) := by
      rw [mul_pow]
      have hcn : (3 / c ^ (r + 2)) * (c ^ (r + 2) * scale r n ^ (r + 2) * Real.exp (-(c * scale r n))) =
          3 * scale r n ^ (r + 2) * Real.exp (-c * scale r n) := by
        have hc' : c ^ (r + 2) ≠ 0 := (pow_pos hc _).ne'
        have : -(c * scale r n) = -c * scale r n := by ring
        rw [this]; field_simp
      rw [hcn]
      have : 2 * (n : ℝ) + 1 ≤ 3 * scale r n ^ (r + 2) := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    exact h3
  · simpa using hexp.const_mul (3 / c ^ (r + 2))

private lemma eventually_log_diag_div_scale_ge {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((r : ℝ) + 1) * amplitude r - ε ≤
        Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) / scale r n := by
  -- Choose α > 1 and δ = α - 1 > 0 close enough to 1, 0
  let g (x : ℝ) : ℝ := (1 + (r : ℝ) * (1 - (x - 1))) * amplitude r / x ^ r
  have hg_cont : ContinuousAt g 1 := by
    unfold g
    refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
    fun_prop
  have hg1 : g 1 = ((r : ℝ) + 1) * amplitude r := by
    unfold g; ring
  have hnhds : ∀ᶠ x in 𝓝 (1 : ℝ), ((r : ℝ) + 1) * amplitude r - ε / 2 < g x := by
    rw [← hg1]
    exact hg_cont.eventually (Ioi_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨η, hη, hball⟩ := hnhds
  let α : ℝ := 1 + min (η / 2) (1 / 4)
  have hα1 : 1 < α := by
    dsimp [α]; linarith [lt_min (half_pos hη) (show (0 : ℝ) < 1 / 4 by norm_num)]
  have hα0 : 0 < α := by linarith
  let δ : ℝ := α - 1
  have hδ0 : 0 < δ := by linarith
  have hδ_lt : δ < 1 / 2 := by
    dsimp [δ, α]
    linarith [min_le_right (η / 2) (1 / 4)]
  have hgα : ((r : ℝ) + 1) * amplitude r - ε / 2 < g α := by
    apply hball
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    dsimp [α]
    linarith [min_le_left (η / 2) (1 / 4)]
  -- Set up the asymptotic limits at t = α * temperature r n
  have hmu_lim := tendsto_muInfty_alpha hr hα0
  have heul_lim := tendsto_eulerLog_alpha hr hα0
  have hpoly_lim := tendsto_poly_exp_neg_scale hr (c := 2 * α * amplitude r)
    (mul_pos (mul_pos two_pos hα0) (amplitude_pos hr))
  have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-(2 * α * amplitude r) * scale r n)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_scale_atTop hr).const_mul_atTop_of_neg
        (show -(2 * α * amplitude r) < 0 by linarith [mul_pos (mul_pos two_pos hα0) (amplitude_pos hr)]))
  -- Constants for Δ = c * n
  have hα_inv : 1 / α ^ (r + 1) < 1 := by
    rw [div_lt_one (pow_pos hα0 _)]
    exact one_lt_pow₀ hα1 (by omega)
  let c : ℝ := min (δ / (2 * α ^ (r + 1))) ((1 - 1 / α ^ (r + 1)) / 2)
  have hc0 : 0 < c := lt_min (by positivity) (by linarith)
  -- Eventually: boxMean / n → 1 / α^(r+1), so Δ = c * n works for both upper and lower bounds
  have hboxMean_lim : ∀ i : Fin r,
      Tendsto (fun n : ℕ => boxMean r n (α * temperature r n) i / (n : ℝ))
        atTop (𝓝 (1 / α ^ (r + 1))) := by
    intro i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => (1 - (2 * (n : ℝ) + 1) * Real.exp (-(2 * α * amplitude r) * scale r n)) *
        (1 - Real.exp (-(2 * α * amplitude r) * scale r n)) ^ (r - 1) *
        (muInfty r (α * temperature r n) / (n : ℝ)))
      (h := fun n : ℕ => muInfty r (α * temperature r n) / (n : ℝ))
    · have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpoly_lim).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).pow (r - 1))
      simpa using h1.mul hmu_lim
    · exact hmu_lim
    · filter_upwards [eventually_ge_atTop 1, hpoly_lim.eventually (Iio_mem_nhds one_pos)] with n hn hsm
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have ht : 0 < α * temperature r n :=
        mul_pos hα0 (div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _))
      have h2nt : -2 * (n : ℝ) * (α * temperature r n) = -(2 * α * amplitude r) * scale r n := by
        calc -2 * (n : ℝ) * (α * temperature r n)
            = -2 * α * (temperature r n * (n : ℝ)) := by ring
          _ = -2 * α * (amplitude r * scale r n) := by rw [temperature_mul_n hn]
          _ = -(2 * α * amplitude r) * scale r n := by ring
      have hge := boxMean_ge_muInfty hr ht (by rw [h2nt]; exact hsm.le) i
      rw [h2nt] at hge
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hge hn'.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have ht : 0 < α * temperature r n :=
        mul_pos hα0 (div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _))
      exact div_le_div_of_nonneg_right (boxMean_le_muInfty hr ht i) hn'.le
  -- Variance / n^2 → 0
  have hvar_lim : Tendsto (fun n : ℕ =>
      (∑ i : Fin r, boxVar r n (α * temperature r n) i) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    let C : ℝ := (r : ℝ) * (216 / (2 ^ (r - 1) * (α * amplitude r) ^ (r + 2))) *
      ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1)
    have hscale_inv : Tendsto (fun n : ℕ => C / scale r n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_scale_atTop hr)
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have ht : 0 < α * temperature r n :=
        mul_pos hα0 (div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _))
      apply div_nonneg
      · apply Finset.sum_nonneg; intro i _
        unfold boxVar
        apply Finset.sum_nonneg; intro v hv
        have hlt := vecWeight_lt_one hr ht (oddBox_mem_odd hv)
        have hpos := vecWeight_pos (α * temperature r n) v
        have : 0 < 1 - vecWeight (α * temperature r n) v := sub_pos.mpr hlt
        positivity
      · positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have ht : 0 < α * temperature r n :=
        mul_pos hα0 (div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _))
      have hsum_le : ∑ i : Fin r, boxVar r n (α * temperature r n) i ≤
          (r : ℝ) * ((216 / (2 ^ (r - 1) * (α * temperature r n) ^ (r + 2))) *
            ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1)) := by
        calc ∑ i : Fin r, boxVar r n (α * temperature r n) i
            ≤ ∑ _i : Fin r, ((216 / (2 ^ (r - 1) * (α * temperature r n) ^ (r + 2))) *
                ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1)) :=
              Finset.sum_le_sum (fun i _ => boxVar_le hr ht i)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow_eq : ((α * temperature r n) ^ (r + 2))⁻¹ / (n : ℝ) ^ 2 =
          ((α * amplitude r) ^ (r + 2))⁻¹ / scale r n := by
        unfold temperature scale
        have h1 : ((n : ℝ) ^ (1 / ((r : ℝ) + 1))) ^ (r + 2) =
            (n : ℝ) ^ (((r : ℝ) + 2) / ((r : ℝ) + 1)) := by
          rw [← Real.rpow_mul_natCast hn'.le]
          congr 1; push_cast; ring
        have h2 : (n : ℝ) ^ (((r : ℝ) + 2) / ((r : ℝ) + 1)) / (n : ℝ) ^ 2 = (scale r n)⁻¹ := by
          unfold scale
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn', ← Real.rpow_neg hn'.le]
          congr 1; push_cast; field_simp; ring
        rw [mul_div_assoc', div_pow, inv_div, h1, div_right_comm, h2]
        unfold scale
        have h3 : (α * amplitude r) ^ (r + 2) ≠ 0 :=
          (pow_pos (mul_pos hα0 (amplitude_pos hr)) _).ne'
        have h4 : (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
        field_simp
      calc (∑ i : Fin r, boxVar r n (α * temperature r n) i) / (n : ℝ) ^ 2
          ≤ ((r : ℝ) * ((216 / (2 ^ (r - 1) * (α * temperature r n) ^ (r + 2))) *
              ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1))) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
        _ = C / scale r n := by
            dsimp only [C]
            have hrewrite :
                ((r : ℝ) * ((216 / (2 ^ (r - 1) * (α * temperature r n) ^ (r + 2))) *
                  ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1))) / (n : ℝ) ^ 2 =
                (r : ℝ) * (216 / 2 ^ (r - 1)) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1)) *
                  (((α * temperature r n) ^ (r + 2))⁻¹ / (n : ℝ) ^ 2) := by
              have h1 : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
              have h2 : (α * temperature r n) ^ (r + 2) ≠ 0 := (pow_pos ht _).ne'
              have h3 : (n : ℝ) ^ 2 ≠ 0 := (pow_pos hn' 2).ne'
              field_simp
            rw [hrewrite, hpow_eq]
            have h1 : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
            have h2 : (α * amplitude r) ^ (r + 2) ≠ 0 :=
              (pow_pos (mul_pos hα0 (amplitude_pos hr)) _).ne'
            have h3 : scale r n ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
            field_simp
    · exact hscale_inv
  -- Combine all eventually conditions!
  have hev_upper : ∀ᶠ n : ℕ in atTop, ∀ i : Fin r,
      boxMean r n (α * temperature r n) i + c * (n : ℝ) ≤ (n : ℝ) - 2 := by
    rw [eventually_all]
    intro i
    have hlim : Tendsto (fun n : ℕ => boxMean r n (α * temperature r n) i / (n : ℝ) + c + 2 / (n : ℝ))
        atTop (𝓝 (1 / α ^ (r + 1) + c + 0)) :=
      ((hboxMean_lim i).add tendsto_const_nhds).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hlt1 : 1 / α ^ (r + 1) + c + 0 < 1 := by
      have : c ≤ (1 - 1 / α ^ (r + 1)) / 2 := min_le_right _ _
      linarith
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hlt1)] with n hn hlt
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_lt_mul_of_pos_right hlt hn'
    field_simp at this
    linarith
  have hev_lower : ∀ᶠ n : ℕ in atTop, ∀ i : Fin r,
      (1 - δ) * (n : ℝ) / α ^ (r + 1) ≤ boxMean r n (α * temperature r n) i - c * (n : ℝ) := by
    rw [eventually_all]
    intro i
    have hlim : Tendsto (fun n : ℕ => boxMean r n (α * temperature r n) i / (n : ℝ) - c)
        atTop (𝓝 (1 / α ^ (r + 1) - c)) :=
      (hboxMean_lim i).sub tendsto_const_nhds
    have hgt : (1 - δ) / α ^ (r + 1) < 1 / α ^ (r + 1) - c := by
      have : c ≤ δ / (2 * α ^ (r + 1)) := min_le_left _ _
      have hpos : 0 < α ^ (r + 1) := pow_pos hα0 _
      have : δ / (2 * α ^ (r + 1)) < δ / α ^ (r + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith
      have : (1 - δ) / α ^ (r + 1) = 1 / α ^ (r + 1) - δ / α ^ (r + 1) := by ring
      linarith
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Ioi_mem_nhds hgt)] with n hn hgt'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_lt_mul_of_pos_right hgt' hn'
    field_simp at this
    rw [div_le_iff₀ (pow_pos hα0 _)]
    linarith
  have hev_var : ∀ᶠ n : ℕ in atTop,
      ∑ i : Fin r, boxVar r n (α * temperature r n) i < (c * (n : ℝ)) ^ 2 / 16 := by
    filter_upwards [eventually_ge_atTop 1, hvar_lim.eventually (Iio_mem_nhds (show 0 < c ^ 2 / 16 by positivity))] with n hn hlt
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ (sq_pos_of_pos hn')] at hlt
    linarith [show (c * (n : ℝ)) ^ 2 / 16 = c ^ 2 / 16 * (n : ℝ) ^ 2 by ring]
  have hev_rhs : ∀ᶠ n : ℕ in atTop,
      ((r : ℝ) + 1) * amplitude r - ε ≤
        (1 - Real.exp (-(2 * α * amplitude r) * scale r n)) ^ r *
          (eulerLog r (α * temperature r n) / scale r n) -
        Real.log (2 * (n : ℝ) ^ r) / scale r n +
        (r : ℝ) * (1 - δ) * amplitude r / α ^ r := by
    have hlim : Tendsto (fun n : ℕ =>
        (1 - Real.exp (-(2 * α * amplitude r) * scale r n)) ^ r *
          (eulerLog r (α * temperature r n) / scale r n) -
        Real.log (2 * (n : ℝ) ^ r) / scale r n +
        (r : ℝ) * (1 - δ) * amplitude r / α ^ r)
        atTop (𝓝 (g α)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).pow r).mul heul_lim
      have h2 := (h1.sub (tendsto_log_div_scale hr)).add
        (tendsto_const_nhds (x := (r : ℝ) * (1 - δ) * amplitude r / α ^ r))
      convert h2 using 1
      dsimp [g, δ]; ring
    exact hlim.eventually (Ioi_mem_nhds (by linarith)) |>.mono (fun _ h => h.le)
  filter_upwards [eventually_ge_atTop 3, hev_upper, hev_lower, hev_var, hev_rhs]
    with n hn hup hlo hvar hbound
  have hn1 : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have ht : 0 < α * temperature r n :=
    mul_pos hα0 (div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _))
  have hΔ : 0 < c * (n : ℝ) := mul_pos hc0 hn'
  have hgw := good_weight_ge hr hn ht hΔ hup hvar
  -- Replace boxMean - Δ with the uniform lower bound (1 - δ) * n / α^(r+1)
  let B := oddBox r n
  let lower : ℝ := (1 - δ) * (n : ℝ) / α ^ (r + 1)
  have hsubG :
      Finset.univ.filter (fun m : B → Fin n =>
        ∀ i : Fin r, boxMean r n (α * temperature r n) i - c * (n : ℝ) ≤
            (∑ v : B, (m v : ℕ) * v.1 i : ℕ) ∧
          ∑ v : B, (m v : ℕ) * v.1 i ≤ n - 2) ⊆
      Finset.univ.filter (fun m : B → Fin n =>
        ∀ i : Fin r, lower ≤ (∑ v : B, (m v : ℕ) * v.1 i : ℕ) ∧
          ∑ v : B, (m v : ℕ) * v.1 i ≤ n - 2) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ m, fun i => ⟨(hlo i).trans (hm.2 i).1, (hm.2 i).2⟩⟩
  have hgw' : (1 / 2 : ℝ) * (∏ v ∈ B, (1 - vecWeight (α * temperature r n) v)⁻¹) ≤
      ∑ m ∈ Finset.univ.filter (fun m : B → Fin n =>
        ∀ i : Fin r, lower ≤ (∑ v : B, (m v : ℕ) * v.1 i : ℕ) ∧
          ∑ v : B, (m v : ℕ) * v.1 i ≤ n - 2),
        ∏ v : B, (vecWeight (α * temperature r n) v.1) ^ (m v : ℕ) :=
    hgw.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubG
      (fun m _ _ => Finset.prod_nonneg (fun v _ => pow_nonneg (vecWeight_pos _ _).le _)))
  set Z := ∏ v ∈ B, (1 - vecWeight (α * temperature r n) v)⁻¹
  have hZ_pos : 0 < Z := Finset.prod_pos (fun v hv =>
    inv_pos.mpr (sub_pos.mpr (vecWeight_lt_one hr ht (oddBox_mem_odd hv))))
  have hdiag_ge := diagonalCount_ge_of_good_weight hr hn (t := α * temperature r n)
    (lower := lower) ht hZ_pos hgw'
  have hlog := Real.log_le_log (mul_pos (div_pos hZ_pos (by positivity)) (Real.exp_pos _)) hdiag_ge
  rw [Real.log_mul (div_pos hZ_pos (by positivity)).ne' (Real.exp_pos _).ne',
    Real.log_div hZ_pos.ne' (by positivity), Real.log_exp] at hlog
  have hlogZ : Real.log Z = ∑ v ∈ B, (-Real.log (1 - vecWeight (α * temperature r n) v)) := by
    dsimp only [Z]
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl; intro v _; rw [Real.log_inv]
    · intro v hv
      exact inv_ne_zero (sub_ne_zero.mpr (vecWeight_lt_one hr ht (oddBox_mem_odd hv)).ne')
  have hlogZ_ge := sum_neg_log_oddBox_ge hr (n := n) ht
  have h2nt : -2 * (n : ℝ) * (α * temperature r n) = -(2 * α * amplitude r) * scale r n := by
    calc -2 * (n : ℝ) * (α * temperature r n)
        = -2 * α * (temperature r n * (n : ℝ)) := by ring
      _ = -2 * α * (amplitude r * scale r n) := by rw [temperature_mul_n hn1]
      _ = -(2 * α * amplitude r) * scale r n := by ring
  rw [h2nt] at hlogZ_ge
  have hscale_pos : 0 < scale r n := Real.rpow_pos_of_pos hn' _
  have hlow_term : (r : ℝ) * (α * temperature r n) * lower / scale r n =
      (r : ℝ) * (1 - δ) * amplitude r / α ^ r := by
    dsimp only [lower]
    have htn := temperature_mul_n (r := r) hn1
    have hα' := hα0.ne'
    have hs' := hscale_pos.ne'
    calc (r : ℝ) * (α * temperature r n) * ((1 - δ) * (n : ℝ) / α ^ (r + 1)) / scale r n
        = (r : ℝ) * (1 - δ) * α * (temperature r n * (n : ℝ)) / (α ^ (r + 1) * scale r n) := by ring
      _ = (r : ℝ) * (1 - δ) * α * (amplitude r * scale r n) / (α ^ (r + 1) * scale r n) := by rw [htn]
      _ = (r : ℝ) * (1 - δ) * amplitude r / α ^ r := by rw [pow_succ]; field_simp
  have hdiv := div_le_div_of_nonneg_right hlog hscale_pos.le
  rw [add_div, sub_div, hlogZ, hlow_term] at hdiv
  have h1 : (1 - Real.exp (-(2 * α * amplitude r) * scale r n)) ^ r *
        (eulerLog r (α * temperature r n) / scale r n) ≤
      (∑ v ∈ B, -Real.log (1 - vecWeight (α * temperature r n) v)) / scale r n := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlogZ_ge hscale_pos.le
  linarith

end OMA_mo_224253_R1_H1

open Filter Topology OMA_mo_224253_R1_H1

theorem OMA.solution : OMA.R_mo_224253_R1.H1 := by
  intro r hr
  change Tendsto (fun n => (Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) -
      (r : ℝ) * amplitude r * scale r n - eulerLog r (temperature r n)) / scale r n)
    atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsaddle : Tendsto (fun n => eulerLog r (temperature r n) / scale r n)
      atTop (𝓝 (amplitude r)) := OMA.R_mo_224253_R1.saddle_leading hr
  have hev_sad : ∀ᶠ n : ℕ in atTop,
      eulerLog r (temperature r n) / scale r n ≤ amplitude r + ε / 4 :=
    hsaddle.eventually (Iio_mem_nhds (by linarith)) |>.mono (fun _ h => h.le)
  have hev_lo := eventually_log_diag_div_scale_ge hr (show 0 < ε / 4 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hev_sad.and hev_lo))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hsad, hlo⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hscale_pos : 0 < scale r n := Real.rpow_pos_of_pos hn' _
  have ht : 0 < temperature r n :=
    div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos hn' _)
  have hup := diagonalCount_log_le hr (n := n) ht
  have htn : (r : ℝ) * temperature r n * (n : ℝ) = (r : ℝ) * amplitude r * scale r n := by
    rw [mul_assoc, temperature_mul_n hn1, ← mul_assoc]
  rw [htn] at hup
  have hle0 : (Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) -
      (r : ℝ) * amplitude r * scale r n - eulerLog r (temperature r n)) / scale r n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hscale_pos.le
  have hge : -ε < (Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) -
      (r : ℝ) * amplitude r * scale r n - eulerLog r (temperature r n)) / scale r n := by
    have hsplit : (Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) -
        (r : ℝ) * amplitude r * scale r n - eulerLog r (temperature r n)) / scale r n =
      Real.log (OMA.S_mo_224253.diagonalCount r n : ℝ) / scale r n -
        (r : ℝ) * amplitude r - eulerLog r (temperature r n) / scale r n := by
      field_simp
    rw [hsplit]
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hge, by linarith⟩
