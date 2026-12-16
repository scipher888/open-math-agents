import OMAReductions.R_itp_relay_channel_R1
open scoped BigOperators Classical
open Finset Filter Topology OMA.S_itp_relay_channel
namespace OMA_itp_relay_channel_H2
private abbrev iK := @IsKernel
private abbrev T8 (A B C D E F G H : Type*) := A × B × C × D × E × F × G × H
private abbrev Fn (n : ℕ) (α : Type*) := Fin n → α
private abbrev VT (K S n : ℕ) (V : Type*) := (Fin K × Fin S) → Fn n V
private abbrev eR := @Equiv.refl
private abbrev eP := @Equiv.prodComm
private abbrev iP := @IsPmf
private abbrev rp_le := @Real.rpow_le_rpow_of_exponent_le
private lemma ml {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc
private lemma mr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
private lemma sz1 {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ a, f a = 0) : ∑ a, f a = 0 := sum_eq_zero fun a _ => h a
private lemma sz2 {α β : Type*} [Fintype α] [Fintype β] {f : α → β → ℝ} (h : ∀ a b, f a b = 0) : ∑ a, ∑ b, f a b = 0 := sz1 fun a => sz1 fun b => h a b
private lemma sz3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {f : α → β → γ → ℝ} (h : ∀ a b c, f a b c = 0) : ∑ a, ∑ b, ∑ c, f a b c = 0 := sz1 fun a => sz2 fun b c => h a b c
private lemma sz4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {f : α → β → γ → δ → ℝ} (h : ∀ a b c d, f a b c d = 0) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = 0 := sz1 fun a => sz3 fun b c d => h a b c d
private lemma sz5 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] {f : α → β → γ → δ → ε → ℝ} (h : ∀ a b c d e, f a b c d e = 0) : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = 0 := sz1 fun a => sz4 fun b c d e => h a b c d e
private lemma sz6 {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ] {f : α → β → γ → δ → ε → ζ → ℝ} (h : ∀ a b c d e g, f a b c d e g = 0) : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = 0 := sz1 fun a => sz5 fun b c d e g => h a b c d e g
private lemma sz7 {α β γ δ ε ζ η : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ] [Fintype η] {f : α → β → γ → δ → ε → ζ → η → ℝ} (h : ∀ a b c d e g i, f a b c d e g i = 0) : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = 0 := sz1 fun a => sz6 fun b c d e g i => h a b c d e g i
private lemma sc {α : Type*} {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x = g x) : ∑ x ∈ s, f x = ∑ x ∈ s, g x := sum_congr rfl h
private lemma sl {α : Type*} {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := sum_le_sum h
private lemma rp2p (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
private lemma nu {α : Type*} [Fintype α] {P : Prop} {a : α} (h : a ∉ univ) : P := (h (mem_univ a)).elim
private lemma spt {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ] (f : α × β → γ) : ∑ x, f x = ∑ a, ∑ b, f (a, b) := Fintype.sum_prod_type f
private lemma pn {α : Type*} {s : Finset α} {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ ∏ a ∈ s, f a := prod_nonneg fun a _ => h a
private lemma sz0 {α : Type*} {s : Finset α} {f : α → ℝ} (h : ∀ a, f a = 0) : ∑ a ∈ s, f a = 0 := sum_eq_zero fun a _ => h a
private abbrev ncn := @Nat.cast_nonneg
private abbrev ncp := @Nat.cast_pos
private abbrev efa := @Fintype.card
private abbrev ms := @mul_sum
private abbrev sm := @sum_mul
private abbrev scc := @sum_comm
private abbrev lll := @lt_of_lt_of_le
private abbrev mn := @mul_nonneg
private abbrev p1 := @prod_eq_one
lemma iP_ne {α : Type*} [Fintype α] {p : α → ℝ} (hp : iP p) : Nonempty α := by
 by_contra h
 rw [not_nonempty_iff] at h
 have : ∑ a : α, p a = 0 := by simp
 linarith [hp.2]
lemma iK_ne {α β : Type*} [Nonempty α] [Fintype β] {K : α → β → ℝ} (hK : iK K) : Nonempty β := by
 obtain ⟨a⟩ := ‹Nonempty α›
 exact iP_ne ⟨hK.1 a, hK.2 a⟩
lemma ira0 {X Xr Y Yr : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Nonempty X] [Nonempty Xr] (W : X × Xr → Y × Yr → ℝ) : IsRelayAchievable W 0 := by
 refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
 have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
 obtain ⟨x0⟩ := ‹Nonempty X›
 obtain ⟨xr0⟩ := ‹Nonempty Xr›
 refine ⟨fun _ _ => x0, fun _ _ => xr0, fun _ => ⟨0, by rw [hM]; exact Nat.zero_lt_one⟩, ?_⟩
 have hsum0 : ∑ m : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))), ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if (⟨0, by rw [hM]; exact Nat.zero_lt_one⟩ : Fin _) ≠ m then ∏ i : Fin n, W (x0, xr0) (y i, yr i) else 0) = 0 := by
   refine sz0 fun m => sz2 fun _ _ =>?_
   have hm : (⟨0, by rw [hM]; exact Nat.zero_lt_one⟩ : Fin _) = m := by ext; have := m.2; omega
   simp [hm]
 rw [hsum0, mul_zero]
 exact hε.le
private def fse (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
 toFun f := (fun i => f i.castSucc, f (Fin.last n))
 invFun p := Fin.snoc p.1 p.2
 left_inv f := by
   ext i
   refine Fin.lastCases ?_ ?_ i
   · simp [Fin.snoc_last]
   · intro j; simp [Fin.snoc_castSucc]
 right_inv p := by
   rcases p with ⟨g, a⟩
   ext i
   · simp [Fin.snoc_castSucc]
   · simp [Fin.snoc_last]
@[simp] lemma fsc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin n) :
   (fse α n).symm (f, x) i.castSucc = f i := Fin.snoc_castSucc (α := fun _ => α) x f i
@[simp] lemma fsl {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) :
   (fse α n).symm (f, x) (Fin.last n) = x := Fin.snoc_last (α := fun _ => α) x f
lemma rp_s1 {X Xr Y Yr : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) (n : ℕ) (x : Fn n X) (relay : ∀ i : Fin n, (Fin i.1 → Yr) → Xr) : ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∏ i : Fin n, W (x i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) = 1 := by
 induction n with
 | zero =>
   simp
 | succ n ih =>
   let eYr := fse Yr n
   let eY := fse Y n
   rw [← Equiv.sum_comp eYr.symm]
   simp_rw [← Equiv.sum_comp eY.symm, spt]
   have hsplit : ∀ (yp : Fn n Yr) (yl : Yr) (zp : Fn n Y) (zl : Y), ∏ i : Fin (n + 1), W (x i, relay i (fun j => eYr.symm (yp, yl) ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (eY.symm (zp, zl) i, eYr.symm (yp, yl) i) = (∏ i : Fin n, W (x i.castSucc, relay i.castSucc (fun j => yp ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (zp i, yp i)) * W (x (Fin.last n), relay (Fin.last n) yp) (zl, yl) := by
     intro yp yl zp zl
     rw [Fin.prod_univ_castSucc]
     congr 1
     · refine Finset.prod_congr rfl fun i _ => ?_
       have h1 : eY.symm (zp, zl) i.castSucc = zp i := Fin.snoc_castSucc (α := fun _ => Y) zl zp i
       have h2 : eYr.symm (yp, yl) i.castSucc = yp i := Fin.snoc_castSucc (α := fun _ => Yr) yl yp i
       have h3 : (fun j : Fin i.castSucc.1 => eYr.symm (yp, yl) ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩) = (fun j : Fin i.1 => yp ⟨j.1, Nat.lt_trans j.2 i.2⟩) := by
         ext j
         exact Fin.snoc_castSucc (α := fun _ => Yr) yl yp ⟨j.1, Nat.lt_trans j.2 i.2⟩
       rw [h1, h2, h3]
       rfl
     · have h1 : eY.symm (zp, zl) (Fin.last n) = zl := Fin.snoc_last (α := fun _ => Y) zl zp
       have h2 : eYr.symm (yp, yl) (Fin.last n) = yl := Fin.snoc_last (α := fun _ => Yr) yl yp
       have h3 : (fun j : Fin (Fin.last n).1 => eYr.symm (yp, yl) ⟨j.1, Nat.lt_trans j.2 (Fin.last n).2⟩) = yp := by
         ext j
         exact Fin.snoc_castSucc (α := fun _ => Yr) yl yp j
       rw [h1, h2, h3]
   simp_rw [hsplit]
   calc ∑ yp : Fn n Yr, ∑ yl : Yr, ∑ zp : Fn n Y, ∑ zl : Y, (∏ i : Fin n, W (x i.castSucc, relay i.castSucc (fun j => yp ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (zp i, yp i)) * W (x (Fin.last n), relay (Fin.last n) yp) (zl, yl) = ∑ yp : Fn n Yr, ∑ zp : Fn n Y, (∏ i : Fin n, W (x i.castSucc, relay i.castSucc (fun j => yp ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (zp i, yp i)) * (∑ yl : Yr, ∑ zl : Y, W (x (Fin.last n), relay (Fin.last n) yp) (zl, yl)) := by
         refine sc fun yp _ => ?_
         rw [scc]
         refine sc fun zp _ => ?_
         rw [ms]
         refine sc fun yl _ => ?_
         rw [ms]
     _ = ∑ yp : Fn n Yr, ∑ zp : Fn n Y, (∏ i : Fin n, W (x i.castSucc, relay i.castSucc (fun j => yp ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (zp i, yp i)) * 1 := by
         refine sc fun yp _ => sc fun zp _ => ?_
         congr 1
         rw [scc]
         simpa [spt] using hW.2 (x (Fin.last n), relay (Fin.last n) yp)
     _ = 1 := by
         simp_rw [mul_one]
         exact ih (fun i => x i.castSucc) (fun i => relay i.castSucc)
lemma rc_bdd {X Xr Y Yr : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) : BddAbove { R : ℝ | IsRelayAchievable W R } := by
 refine ⟨Real.log (max 1 (efa Y : ℝ)) / Real.log 2 + 1, fun R hR => ?_⟩
 by_contra hgt
 push Not at hgt
 obtain ⟨_, hach⟩ := hR
 obtain ⟨N, hN⟩ := hach (1 / 2) (by norm_num)
 set n := max N 2
 have hn2 : 2 ≤ n := le_max_right _ _
 set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
 obtain ⟨enc, relay, dec, herr⟩ := hN n (le_max_left _ _)
 have hM_pos : (0 : ℝ) < (M : ℝ) := by
   have : 1 ≤ M := Nat.le_max_left 1 _
   exact_mod_cast (show 0 < M by omega)
 have hsum_all : ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) = (M : ℝ) := by
   simp_rw [rp_s1 hW]
   simp
 have hcorr : ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y = m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ (efa Y : ℝ) ^ n := by
   have hsw : ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y = m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) = ∑ y : Fn n Y, ∑ yr : Fn n Yr, ∏ i : Fin n, W (enc (dec y) i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) := by
     calc ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y = m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) = ∑ m : Fin M, ∑ y : Fn n Y, ∑ yr : Fn n Yr, (if dec y = m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) := sc fun _ _ => scc
       _ = ∑ y : Fn n Y, ∑ m : Fin M, ∑ yr : Fn n Yr, (if dec y = m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) := scc
       _ = ∑ y : Fn n Y, ∑ yr : Fn n Yr, ∏ i : Fin n, W (enc (dec y) i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) := by
           refine sc fun y _ => ?_
           rw [scc]
           refine sc fun yr _ => ?_
           simp
   rw [hsw]
   calc ∑ y : Fn n Y, ∑ yr : Fn n Yr, ∏ i : Fin n, W (enc (dec y) i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) ≤ ∑ y : Fn n Y, (1 : ℝ) := by
         refine sl fun y _ => ?_
         have hle1 : ∑ yr : Fn n Yr, ∏ i : Fin n, W (enc (dec y) i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) ≤ ∑ yr : Fn n Yr, ∑ y' : Fn n Y, ∏ i : Fin n, W (enc (dec y) i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y' i, yr i) := by
           refine sl fun yr _ => ?_
           exact single_le_sum (f := fun y' : Fn n Y => ∏ i : Fin n, W (enc (dec y) i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y' i, yr i)) (fun y' _ => prod_nonneg fun i _ => hW.1 _ _) (mem_univ y)
         exact hle1.trans_eq (rp_s1 hW n (enc (dec y)) relay)
     _ = (efa Y : ℝ) ^ n := by simp
 have hsplit_sum : ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y ≠ m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) + ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y = m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) = (M : ℝ) := by
   rw [← hsum_all, ← sum_add_distrib]
   refine sc fun m _ => ?_
   rw [← sum_add_distrib]
   refine sc fun yr _ => ?_
   rw [← sum_add_distrib]
   refine sc fun y _ => ?_
   by_cases h : dec y = m <;> simp [h]
 have hM_le : (M : ℝ) ≤ 2 * (efa Y : ℝ) ^ n := by
   have herr' : ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y ≠ m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ (M : ℝ) / 2 := by
     have h1 : (1 : ℝ) / (M : ℝ) * ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y ≠ m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ 1 / 2 := herr
     have h2 := ml h1 hM_pos.le
     have h3 : (M : ℝ) * ((1 : ℝ) / (M : ℝ) * ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y ≠ m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0)) = ∑ m : Fin M, ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if dec y ≠ m then ∏ i : Fin n, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) := by field_simp [hM_pos.ne']
     linarith
   linarith
 have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (M : ℝ) := by
   have h1 : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
   linarith [Nat.sub_one_lt_floor ((2 : ℝ) ^ ((n : ℝ) * R))]
 have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
 have hbase : max 1 (efa Y : ℝ) * 2 < (2 : ℝ) ^ R := by
   have h1 : Real.log (max 1 (efa Y : ℝ) * 2) < R * Real.log 2 := by
     rw [Real.log_mul (by positivity) (by norm_num)]
     have := (div_lt_iff₀ hlog2).mp (show Real.log (max 1 (efa Y : ℝ)) / Real.log 2 < R - 1 by linarith)
     linarith
   have h2 := Real.exp_lt_exp.mpr h1
   rw [Real.exp_log (by positivity)] at h2
   have h3 : Real.exp (R * Real.log 2) = (2 : ℝ) ^ R := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
   linarith
 have hpow_gt : (max 1 (efa Y : ℝ) * 2) ^ n < (2 : ℝ) ^ ((n : ℝ) * R) := by
   have h1 : ((2 : ℝ) ^ R) ^ n = (2 : ℝ) ^ ((n : ℝ) * R) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
   rw [← h1]
   exact pow_lt_pow_left₀ hbase (by positivity) (by omega)
 have hY_le : (efa Y : ℝ) ^ n ≤ (max 1 (efa Y : ℝ)) ^ n := pow_le_pow_left₀ (ncn _) (le_max_right _ _) n
 have h2n : (2 : ℝ) * (efa Y : ℝ) ^ n + 1 ≤ (max 1 (efa Y : ℝ) * 2) ^ n := by
   rw [mul_pow]
   have h1 : (1 : ℝ) ≤ (max 1 (efa Y : ℝ)) ^ n := one_le_pow₀ (le_max_left _ _)
   have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
     calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
       _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
   nlinarith [pow_nonneg (le_trans zero_le_one (le_max_left 1 (efa Y : ℝ))) n]
 linarith
lemma pPmf {α β : Type*} [Fintype α] [Fintype β] (f : α → β) {p : α → ℝ} (hp : iP p) : iP (push f p) := by
 refine ⟨fun b => sum_nonneg fun a _ => by split <;> [exact hp.1 a; exact le_rfl], ?_⟩
 unfold push
 rw [scc]
 simp [hp.2]
lemma pc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : β → γ) (f : α → β) (p : α → ℝ) :
   push g (push f p) = push (g ∘ f) p := by
 ext c
 unfold push
 calc ∑ b : β, (if g b = c then ∑ a : α, if f a = b then p a else 0 else 0) = ∑ b : β, ∑ a : α, (if g b = c then (if f a = b then p a else 0) else 0) := sc fun b _ => by split <;> simp
   _ = ∑ a : α, ∑ b : β, (if g b = c then (if f a = b then p a else 0) else 0) := scc
   _ = ∑ a : α, if g (f a) = c then p a else 0 := by
       refine sc fun a _ => ?_
       rw [sum_eq_single (f a)]
       · simp
       · intro b _ hb; simp [Ne.symm hb]
       · exact nu
lemma ent_push_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : α → ℝ) : ent (push e p) = ent p := by
 unfold ent push
 rw [← Equiv.sum_comp e]
 refine sc fun a _ => ?_
 congr 2
 rw [sum_eq_single a]
 · simp
 · intro a' _ ha'; simp [e.injective.ne ha']
 · exact nu
lemma kl_nonneg {α : Type*} [Fintype α] {p q : α → ℝ} (hp : iP p) (hq : iP q) (habs : ∀ a, q a = 0 → p a = 0) : 0 ≤ ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / q a) := by
 have hpt : ∀ a : α, p a - q a ≤ if p a = 0 then 0 else p a * Real.log (p a / q a) := by
   intro a
   by_cases hpa : p a = 0
   · simp [hpa, hq.1 a]
   · simp only [hpa, ite_false]
     have hpa_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
     have hqa_pos : 0 < q a := lt_of_le_of_ne (hq.1 a) (fun h => hpa (habs a h.symm))
     have hlog := Real.log_le_sub_one_of_pos (div_pos hqa_pos hpa_pos)
     have hneg : Real.log (q a / p a) = -Real.log (p a / q a) := by rw [Real.log_div hqa_pos.ne' hpa_pos.ne', Real.log_div hpa_pos.ne' hqa_pos.ne']; ring
     have h1 : 1 - q a / p a ≤ Real.log (p a / q a) := by linarith
     have h2 := ml h1 hpa_pos.le
     have h3 : p a * (1 - q a / p a) = p a - q a := by field_simp [hpa_pos.ne']
     linarith
 calc (0 : ℝ) = ∑ a : α, (p a - q a) := by rw [sum_sub_distrib, hp.2, hq.2, sub_self]
   _ ≤ ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / q a) := sl fun a _ => hpt a
lemma le_push_self {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → β) (a : α) : p a ≤ push f p (f a) := by
 unfold push
 have h := single_le_sum (f := fun x : α => if f x = f a then p x else 0) (fun x _ => by split <;> [exact hp x; exact le_rfl]) (mem_univ a)
 simpa using h
lemma ent_push_mul_log_two {α δ : Type*} [Fintype α] [Fintype δ] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → δ) : ent (push f p) * Real.log 2 = ∑ t : α, if p t = 0 then 0 else -(p t * Real.log (push f p (f t))) := by
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 unfold ent
 rw [sm]
 simp_rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
 have h1 : ∀ d : δ, -(push f p d * Real.log (push f p d)) = ∑ t : α, if f t = d then (if p t = 0 then 0 else -(p t * Real.log (push f p (f t)))) else 0 := by
   intro d
   by_cases hd : push f p d = 0
   · rw [hd, zero_mul, neg_zero]
     symm; refine sz0 fun t => ?_
     split
     · next hft =>
       have hle : p t ≤ push f p d := by rw [← hft]; exact le_push_self hp f t
       have hpt0 : p t = 0 := le_antisymm (by linarith) (hp t)
       simp [hpt0]
     · rfl
   · calc -(push f p d * Real.log (push f p d)) = -((∑ t : α, if f t = d then p t else 0) * Real.log (push f p d)) := rfl
       _ = ∑ t : α, if f t = d then -(p t * Real.log (push f p d)) else 0 := by
           rw [sm, ← Finset.sum_neg_distrib]
           refine sc fun t _ => by split <;> simp
       _ = ∑ t : α, if f t = d then (if p t = 0 then 0 else -(p t * Real.log (push f p (f t)))) else 0 := by
           refine sc fun t _ => ?_
           split
           · next hft => rw [hft]; by_cases hpt : p t = 0 <;> simp [hpt]
           · rfl
 have h1' : ∀ d : δ, -push f p d * Real.log (push f p d) = ∑ t : α, if f t = d then (if p t = 0 then 0 else -(p t * Real.log (push f p (f t)))) else 0 := by
   intro d; rw [neg_mul]; exact h1 d
 rw [sc fun d _ => h1' d]
 rw [scc]
 refine sc fun t _ => ?_
 rw [sum_eq_single (f t)]
 · simp
 · intro d _ hd; simp [Ne.symm hd]
 · exact nu
lemma cmi_nn {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ} (hp : iP p) : 0 ≤ cmi p := by
 set pAC := push (fun t : α × β × γ => (t.1, t.2.2)) p
 set pBC := push (fun t : α × β × γ => (t.2.1, t.2.2)) p
 set pC := push (fun t : α × β × γ => t.2.2) p
 have hpAC := pPmf (fun t : α × β × γ => (t.1, t.2.2)) hp
 have hpBC := pPmf (fun t : α × β × γ => (t.2.1, t.2.2)) hp
 have hpC := pPmf (fun t : α × β × γ => t.2.2) hp
 let q : α × β × γ → ℝ := fun t => if pC t.2.2 = 0 then 0 else pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / pC t.2.2
 have hpAC_sum : ∀ c : γ, ∑ a : α, pAC (a, c) = pC c := by
   intro c
   have h1 : pC c = push Prod.snd pAC c := (congrFun (pc Prod.snd (fun t : α × β × γ => (t.1, t.2.2)) p) c).symm
   rw [h1]; unfold push
   rw [spt]
   refine sc fun a _ => ?_
   rw [sum_eq_single c]
   · simp
   · intro b _ hbc; simp [hbc]
   · exact nu
 have hpBC_sum : ∀ c : γ, ∑ b : β, pBC (b, c) = pC c := by
   intro c
   have h1 : pC c = push Prod.snd pBC c := (congrFun (pc Prod.snd (fun t : α × β × γ => (t.2.1, t.2.2)) p) c).symm
   rw [h1]; unfold push
   rw [spt]
   refine sc fun b _ => ?_
   rw [sum_eq_single c]
   · simp
   · intro b' _ hbc; simp [hbc]
   · exact nu
 have hq : iP q := by
   refine ⟨fun t => by dsimp [q]; split; exact le_rfl; exact div_nonneg (mn (hpAC.1 _) (hpBC.1 _)) (hpC.1 _), ?_⟩
   calc ∑ t : α × β × γ, q t = ∑ c : γ, ∑ a : α, ∑ b : β, q (a, b, c) := by
         simp_rw [spt]
         exact (sc fun a _ => scc).trans scc
     _ = ∑ c : γ, pC c := by
         refine sc fun c _ => ?_
         by_cases hc : pC c = 0
         · simp [q, hc]
         · dsimp [q]; simp only [hc, ite_false]
           simp_rw [← Finset.sum_div, ← ms, hpBC_sum c, ← sm, hpAC_sum c]
           field_simp [hc]
     _ = 1 := hpC.2
 have habs : ∀ t : α × β × γ, q t = 0 → p t = 0 := by
   intro t hqt
   have hle_AC : p t ≤ pAC (t.1, t.2.2) := le_push_self hp.1 (fun x : α × β × γ => (x.1, x.2.2)) t
   have hle_BC : p t ≤ pBC (t.2.1, t.2.2) := le_push_self hp.1 (fun x : α × β × γ => (x.2.1, x.2.2)) t
   have hle_C : p t ≤ pC t.2.2 := le_push_self hp.1 (fun x : α × β × γ => x.2.2) t
   dsimp [q] at hqt
   by_cases hc : pC t.2.2 = 0
   · linarith [hp.1 t]
   · simp only [hc, ite_false, div_eq_zero_iff, mul_eq_zero] at hqt
     rcases hqt with (h | h) | h
     · linarith [hp.1 t]
     · linarith [hp.1 t]
     · exact h.elim
 have hkl := kl_nonneg hp hq habs
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 suffices hEq : cmi p * Real.log 2 = ∑ t : α × β × γ, if p t = 0 then 0 else p t * Real.log (p t / q t) by
   nlinarith
 unfold cmi
 rw [sub_mul, sub_mul, add_mul, ent_push_mul_log_two hp.1 (fun t : α × β × γ => (t.1, t.2.2)), ent_push_mul_log_two hp.1 (fun t : α × β × γ => (t.2.1, t.2.2)), ent_push_mul_log_two hp.1 (fun t : α × β × γ => t.2.2)]
 have hent_p : ent p * Real.log 2 = ∑ t : α × β × γ, if p t = 0 then 0 else -(p t * Real.log (p t)) := by
   unfold ent
   rw [sm]
   refine sc fun t _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases hpt : p t = 0 <;> simp [hpt]
 rw [hent_p, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
 refine sc fun t _ => ?_
 by_cases hpt : p t = 0
 · simp [hpt]
 · simp only [hpt, ite_false]
   have hpt_pos : 0 < p t := lt_of_le_of_ne (hp.1 t) (Ne.symm hpt)
   have hqt_pos : 0 < q t := lt_of_le_of_ne (hq.1 t) (fun h => hpt (habs t h.symm))
   have hpC_pos : 0 < pC t.2.2 := by
     by_contra hle; push Not at hle
     have hc0 : pC t.2.2 = 0 := le_antisymm hle (hpC.1 _)
     have : q t = 0 := by simp [q, hc0]
     linarith
   have hpAC_pos : 0 < pAC (t.1, t.2.2) := lll hpt_pos (le_push_self hp.1 (fun x : α × β × γ => (x.1, x.2.2)) t)
   have hpBC_pos : 0 < pBC (t.2.1, t.2.2) := lll hpt_pos (le_push_self hp.1 (fun x : α × β × γ => (x.2.1, x.2.2)) t)
   have hq_eq : q t = pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / pC t.2.2 := by dsimp [q]; rw [if_neg hpC_pos.ne']
   rw [hq_eq, Real.log_div hpt_pos.ne' (div_pos (mul_pos hpAC_pos hpBC_pos) hpC_pos).ne', Real.log_div (mul_pos hpAC_pos hpBC_pos).ne' hpC_pos.ne', Real.log_mul hpAC_pos.ne' hpBC_pos.ne']
   ring
noncomputable def pP {Q α : Type*} (K : Q → α → ℝ) {n : ℕ} (q : Fn n Q) (a : Fin n → α) : ℝ := ∏ i : Fin n, K (q i) (a i)
lemma pP_nn {Q α : Type*} {K : Q → α → ℝ} (hK : ∀ q a, 0 ≤ K q a) {n : ℕ} (q : Fn n Q) (a : Fin n → α) : 0 ≤ pP K q a := prod_nonneg fun i _ => hK (q i) (a i)
lemma pP_s1 {Q α : Type*} [Fintype α] {K : Q → α → ℝ} (hK : iK K) {n : ℕ} (q : Fn n Q) : ∑ a : Fin n → α, pP K q a = 1 := by
 unfold pP
 rw [← Fintype.prod_sum]
 exact p1 fun i _ => hK.2 (q i)
noncomputable def condEntAlong {Q α : Type*} [Fintype α] (K : Q → α → ℝ) {n : ℕ} (q : Fn n Q) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ent (K (q i))
lemma cmi_equiv {α β γ α' β' γ' : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ'] (eA : α ≃ α') (eB : β ≃ β') (eC : γ ≃ γ') (p : α × β × γ → ℝ) : cmi (push (fun t => (eA t.1, eB t.2.1, eC t.2.2)) p) = cmi p := by
 unfold cmi
 have h1 : push (fun t : α' × β' × γ' => (t.1, t.2.2)) (push (fun t => (eA t.1, eB t.2.1, eC t.2.2)) p) =
     push (Equiv.prodCongr eA eC) (push (fun t : α × β × γ => (t.1, t.2.2)) p) := by
   rw [pc, pc]; rfl
 have h2 : push (fun t : α' × β' × γ' => (t.2.1, t.2.2)) (push (fun t => (eA t.1, eB t.2.1, eC t.2.2)) p) =
     push (Equiv.prodCongr eB eC) (push (fun t : α × β × γ => (t.2.1, t.2.2)) p) := by
   rw [pc, pc]; rfl
 have h3 : push (fun t : α' × β' × γ' => t.2.2) (push (fun t => (eA t.1, eB t.2.1, eC t.2.2)) p) =
     push eC (push (fun t : α × β × γ => t.2.2) p) := by
   rw [pc, pc]; rfl
 have h4 : (fun t : α × β × γ => (eA t.1, eB t.2.1, eC t.2.2)) = ⇑(Equiv.prodCongr eA (Equiv.prodCongr eB eC)) := rfl
 rw [h1, h2, h3, h4, ent_push_equiv, ent_push_equiv, ent_push_equiv, ent_push_equiv]
lemma cmi_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (p : α × β × γ → ℝ) : cmi (push (fun t : α × β × γ => (t.2.1, t.1, t.2.2)) p) = cmi p := by
 unfold cmi
 have h1 : push (fun t : β × α × γ => (t.1, t.2.2)) (push (fun t : α × β × γ => (t.2.1, t.1, t.2.2)) p) =
     push (fun t : α × β × γ => (t.2.1, t.2.2)) p := by rw [pc]; rfl
 have h2 : push (fun t : β × α × γ => (t.2.1, t.2.2)) (push (fun t : α × β × γ => (t.2.1, t.1, t.2.2)) p) =
     push (fun t : α × β × γ => (t.1, t.2.2)) p := by rw [pc]; rfl
 have h3 : push (fun t : β × α × γ => t.2.2) (push (fun t : α × β × γ => (t.2.1, t.1, t.2.2)) p) =
     push (fun t : α × β × γ => t.2.2) p := by rw [pc]; rfl
 let e : (α × β × γ) ≃ (β × α × γ) :=
   ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2), fun _ => rfl, fun _ => rfl⟩
 have h4 : ent (push (fun t : α × β × γ => (t.2.1, t.1, t.2.2)) p) = ent p := ent_push_equiv e p
 rw [h1, h2, h3, h4]; ring
lemma cmi_cr {α β₁ β₂ γ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype γ] (p : α × (β₁ × β₂) × γ → ℝ) : cmi p = cmi (push (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.1, t.2.2)) p) + cmi (push (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p) := by
 unfold cmi
 simp only [pc]
 let e1 : (α × (β₁ × β₂) × γ) ≃ (α × β₂ × (β₁ × γ)) :=
   ⟨fun t => (t.1, t.2.1.2, (t.2.1.1, t.2.2)), fun t => (t.1, (t.2.2.1, t.2.1), t.2.2.2), fun _ => rfl, fun _ => rfl⟩
 let e2 : ((β₁ × β₂) × γ) ≃ (β₂ × (β₁ × γ)) :=
   ⟨fun t => (t.1.2, (t.1.1, t.2)), fun t => ((t.2.1, t.1), t.2.2), fun _ => rfl, fun _ => rfl⟩
 let e3 : (α × β₁ × γ) ≃ (α × (β₁ × γ)) :=
   ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2), fun _ => rfl, fun _ => rfl⟩
 have h1 : ent (push (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p) = ent p := ent_push_equiv e1 p
 have h2 : ent (push ((fun t : α × β₂ × (β₁ × γ) => (t.2.1, t.2.2)) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2)))) p) = ent (push (fun t : α × (β₁ × β₂) × γ => (t.2.1, t.2.2)) p) := by
   have : push ((fun t : α × β₂ × (β₁ × γ) => (t.2.1, t.2.2)) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2)))) p =
       push e2 (push (fun t : α × (β₁ × β₂) × γ => (t.2.1, t.2.2)) p) := by rw [pc]; rfl
   rw [this, ent_push_equiv]
 have h3 : ent (push ((fun t : α × β₂ × (β₁ × γ) => (t.1, t.2.2)) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2)))) p) = ent (push (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.1, t.2.2)) p) := by
   have : push ((fun t : α × β₂ × (β₁ × γ) => (t.1, t.2.2)) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2)))) p =
       push e3 (push (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.1, t.2.2)) p) := by rw [pc]; rfl
   rw [this, ent_push_equiv]
 have h4 : (fun t : α × β₁ × γ => (t.1, t.2.2)) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.1, t.2.2)) = (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.2)) := rfl
 have h5 : (fun t : α × β₁ × γ => t.2.2) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.1, t.2.2)) = (fun t : α × (β₁ × β₂) × γ => t.2.2) := rfl
 have h6 : (fun t : α × β₁ × γ => (t.2.1, t.2.2)) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.1, t.2.2)) = (fun t : α × β₂ × (β₁ × γ) => t.2.2) ∘ (fun t : α × (β₁ × β₂) × γ => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) := rfl
 rw [h1, h2, h3, h4, h5, h6]; ring
lemma cmi0_u {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Unique β] (p : α × β × γ → ℝ) : cmi p = 0 := by
 unfold cmi
 let e1 : (α × β × γ) ≃ (α × γ) :=
   { toFun := fun t => (t.1, t.2.2), invFun := fun t => (t.1, default, t.2), left_inv := fun ⟨_, b, _⟩ => by simp [Subsingleton.elim b default], right_inv := fun _ => rfl }
 let e2 : (β × γ) ≃ γ :=
   { toFun := fun t => t.2, invFun := fun c => (default, c), left_inv := fun ⟨b, _⟩ => by simp [Subsingleton.elim b default], right_inv := fun _ => rfl }
 have h1 : ent (push (fun t : α × β × γ => (t.1, t.2.2)) p) = ent p := ent_push_equiv e1 p
 have h2 : ent (push (fun t : α × β × γ => t.2.2) p) = ent (push (fun t : α × β × γ => (t.2.1, t.2.2)) p) := by
   have : push (fun t : α × β × γ => t.2.2) p = push e2 (push (fun t : α × β × γ => (t.2.1, t.2.2)) p) := by rw [pc]; rfl
   rw [this, ent_push_equiv]
 linarith
lemma cmi0_ci {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ} (hp : iP p) {p1 : α × γ → ℝ} {K : γ → β → ℝ} (hK : iK K) (hfac : ∀ a b c, p (a, b, c) = p1 (a, c) * K c b) : cmi p = 0 := by
 have hpAC : push (fun t : α × β × γ => (t.1, t.2.2)) p = p1 := by
   ext ⟨a, c⟩; unfold push
   rw [spt]
   rw [sum_eq_single a]
   · rw [spt]
     refine (sum_congr (g := fun b => p (a, b, c)) rfl fun b _ => ?_).trans ?_
     · rw [sum_eq_single c]
       · simp
       · intro c' _ hc'; simp [hc']
       · exact nu
     · calc ∑ b : β, p (a, b, c) = ∑ b : β, p1 (a, c) * K c b := sc fun b _ => hfac a b c
         _ = p1 (a, c) := by rw [← ms, hK.2 c, mul_one]
   · intro a' _ ha'
     refine sz0 fun bc => ?_
     simp [ha']
   · exact nu
 have hpC : ∀ c : γ, push (fun t : α × β × γ => t.2.2) p c = ∑ a : α, p1 (a, c) := by
   intro c
   have h1 : push (fun t : α × β × γ => t.2.2) p c = push Prod.snd p1 c := by rw [← hpAC, pc]; rfl
   rw [h1]; unfold push; rw [spt]
   refine sc fun a _ => ?_
   rw [sum_eq_single c]
   · simp
   · intro c' _ hc'; simp [hc']
   · exact nu
 have hpBC : ∀ b c, push (fun t : α × β × γ => (t.2.1, t.2.2)) p (b, c) =
     push (fun t : α × β × γ => t.2.2) p c * K c b := by
   intro b c; unfold push
   rw [spt]
   refine (sum_congr (g := fun a => p (a, b, c)) rfl fun a _ => ?_).trans ?_
   · rw [sum_eq_single (b, c)]
     · simp
     · intro bc _ hbc; simp [hbc]
     · exact nu
   · calc ∑ a : α, p (a, b, c) = ∑ a : α, p1 (a, c) * K c b := sc fun a _ => hfac a b c
       _ = (∑ a : α, p1 (a, c)) * K c b := (sm _ _ _).symm
       _ = push (fun t : α × β × γ => t.2.2) p c * K c b := by rw [hpC c]
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 suffices h0 : cmi p * Real.log 2 = 0 by nlinarith
 unfold cmi
 rw [sub_mul, sub_mul, add_mul, ent_push_mul_log_two hp.1 (fun t : α × β × γ => (t.1, t.2.2)), ent_push_mul_log_two hp.1 (fun t : α × β × γ => (t.2.1, t.2.2)), ent_push_mul_log_two hp.1 (fun t : α × β × γ => t.2.2)]
 have hent_p : ent p * Real.log 2 = ∑ t : α × β × γ, if p t = 0 then 0 else -(p t * Real.log (p t)) := by
   unfold ent; rw [sm]
   refine sc fun t _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases hpt : p t = 0 <;> simp [hpt]
 rw [hent_p, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
 refine sum_eq_zero fun ⟨a, b, c⟩ _ => ?_
 by_cases hpt : p (a, b, c) = 0
 · simp [hpt]
 · simp only [hpt, ite_false]
   have hpos : 0 < p (a, b, c) := lt_of_le_of_ne (hp.1 _) (Ne.symm hpt)
   have hfac' := hfac a b c
   have hpAC_pos : 0 < p1 (a, c) := by
     have : p (a, b, c) ≤ p1 (a, c) := by rw [← hpAC]; exact le_push_self hp.1 (fun t : α × β × γ => (t.1, t.2.2)) (a, b, c)
     linarith
   have hKp : 0 < K c b := by
     by_contra h; push Not at h
     have h0 : K c b = 0 := le_antisymm h (hK.1 c b)
     rw [h0, mul_zero] at hfac'; exact hpt hfac'
   have hpC_pos : 0 < push (fun t : α × β × γ => t.2.2) p c := lll hpos (le_push_self hp.1 (fun t : α × β × γ => t.2.2) (a, b, c))
   rw [hpAC, hpBC, hfac', Real.log_mul hpAC_pos.ne' hKp.ne', Real.log_mul hpC_pos.ne' hKp.ne']
   ring
lemma t7Pmf {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) : iP (thm7Joint W pQ pW pU pX pXr pV) := by
 refine ⟨fun ⟨q, w, u, x, xr, y, yr, v⟩ => ?_, ?_⟩
 · unfold thm7Joint
   exact mn (mn (mn (mn (mn (mn (hpQ.1 q) (hpW.1 q w)) (hpU.1 (w, q) u)) (hpX.1 (u, q) x)) (hpXr.1 (w, q) xr)) (hW.1 (x, xr) (y, yr))) (hpV.1 (u, xr, yr, q) v)
 · unfold thm7Joint
   simp_rw [spt]
   have stepV : ∀ q w u x xr y yr, ∑ v : V, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr * W (x, xr) (y, yr) * pV (u, xr, yr, q) v = pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr * W (x, xr) (y, yr) := by
     intro q w u x xr y yr; rw [← ms, hpV.2, mul_one]
   simp_rw [stepV]
   have stepYYr : ∀ q w u x xr, ∑ y : Y, ∑ yr : Yr, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr * W (x, xr) (y, yr) = pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr := by
     intro q w u x xr
     simp_rw [← ms]
     have h1 : ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x, xr)
     rw [h1, mul_one]
   simp_rw [stepYYr]
   have stepXr : ∀ q w u x, ∑ xr : Xr, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr = pQ q * pW q w * pU (w, q) u * pX (u, q) x := by
     intro q w u x; rw [← ms, hpXr.2, mul_one]
   simp_rw [stepXr]
   have stepX : ∀ q w u, ∑ x : X, pQ q * pW q w * pU (w, q) u * pX (u, q) x = pQ q * pW q w * pU (w, q) u := by intro q w u; rw [← ms, hpX.2, mul_one]
   simp_rw [stepX]
   have stepU : ∀ q w, ∑ u : U, pQ q * pW q w * pU (w, q) u = pQ q * pW q w := by intro q w; rw [← ms, hpU.2, mul_one]
   simp_rw [stepU]
   have stepW : ∀ q, ∑ w : Wa, pQ q * pW q w = pQ q := by intro q; rw [← ms, hpW.2, mul_one]
   simp_rw [stepW]
   exact hpQ.2
lemma pT7nV {X Xr Y Yr Q Wa U V V' δ : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] [Fintype V'] (W : X × Xr → Y × Yr → ℝ) (pQ : Q → ℝ) (pW : Q → Wa → ℝ) (pU : Wa × Q → U → ℝ) (pX : U × Q → X → ℝ) (pXr : Wa × Q → Xr → ℝ) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) {pV' : U × Xr × Yr × Q → V' → ℝ} (hpV' : iK pV') (f : Q × Wa × U × X × Xr × Y × Yr → δ) :
   push (fun t : T8 Q Wa U X Xr Y Yr V => f (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)) (thm7Joint W pQ pW pU pX pXr pV) =
   push (fun t : T8 Q Wa U X Xr Y Yr V' => f (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)) (thm7Joint W pQ pW pU pX pXr pV') := by
 ext d; unfold push thm7Joint
 simp_rw [spt]
 refine sc fun q _ => sc fun w _ => sc fun u _ => sc fun x _ => sc fun xr _ => sc fun y _ => sc fun yr _ => ?_
 by_cases h : f (q, w, u, x, xr, y, yr) = d
 · simp only [h, ite_true, ← ms, hpV.2, hpV'.2, mul_one]
 · simp [h]
lemma t7dp {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) ≤
   cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := by
 intro J
 have hJ := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 let p_all := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J
 let p_all' := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.2.2.2.2.1, t.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J
 have heq : cmi p_all = cmi p_all' := by
   have : p_all' = push (fun t : V × (X × Yr) × (U × Xr × Y × Q) => (eR V t.1, eP X Yr t.2.1, eR (U × Xr × Y × Q) t.2.2)) p_all := by
     dsimp [p_all, p_all']; rw [pc]; rfl
   rw [this, cmi_equiv]
 have hcr1 := cmi_cr p_all
 have hcr2 := cmi_cr p_all'
 have hnn : 0 ≤ cmi (push (fun t : V × (X × Yr) × (U × Xr × Y × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
 have hzero : cmi (push (fun t : V × (Yr × X) × (U × Xr × Y × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all') = 0 := by
   rw [← cmi_symm]
   set p_ind := push (fun t : V × X × (Yr × U × Xr × Y × Q) => (t.2.1, t.1, t.2.2)) (push (fun t : V × (Yr × X) × (U × Xr × Y × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all')
   have hp_ind : iP p_ind := pPmf _ (pPmf _ (pPmf _ hJ))
   let p1 : X × (Yr × U × Xr × Y × Q) → ℝ := fun ⟨x, yr, u, xr, y, q⟩ => ∑ w : Wa, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr * W (x, xr) (y, yr)
   let KV : Yr × U × Xr × Y × Q → V → ℝ := fun ⟨yr, u, xr, _, q⟩ v => pV (u, xr, yr, q) v
   have hKV : iK KV := ⟨fun _ _ => hpV.1 _ _, fun _ => hpV.2 _⟩
   refine cmi0_ci hp_ind hKV (p1 := p1) fun x v ⟨yr, u, xr, y, q⟩ => ?_
   have hcomp : p_ind = push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.2.2.2.2.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J := by
     dsimp [p_ind, p_all']; rw [pc, pc]; rfl
   rw [hcomp]; dsimp [p1, KV, J]; unfold push thm7Joint
   rw [sm]
   simp_rw [spt]
   rw [sum_eq_single q]
   · refine sc fun w _ => ?_
     rw [sum_eq_single u]
     · rw [sum_eq_single x]
       · rw [sum_eq_single xr]
         · rw [sum_eq_single y]
           · rw [sum_eq_single yr]
             · rw [sum_eq_single v]
               · simp
               · intro v' _ hv'; simp [hv']
               · exact nu
             · intro yr' _ hyr'; exact sz0 fun _ => by simp [hyr']
             · exact nu
           · intro y' _ hy'; exact sz2 fun _ _ =>by simp [hy']
           · exact nu
         · intro xr' _ hxr'
           exact sz3 fun _ _ _ =>by simp [hxr']
         · exact nu
       · intro x' _ hx'
         exact sz4 fun _ _ _ _ =>by simp [hx']
       · exact nu
     · intro u' _ hu'
       exact sz5 fun _ _ _ _ _ =>by simp [hu']
     · exact nu
   · intro q' _ hq'
     exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hL : cmi (push (fun t : V × (X × Yr) × (U × Xr × Y × Q) => (t.1, t.2.1.1, t.2.2)) p_all) = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := by
   rw [← cmi_symm]; dsimp [p_all]; rw [pc, pc]; rfl
 have hR : cmi (push (fun t : V × (Yr × X) × (U × Xr × Y × Q) => (t.1, t.2.1.1, t.2.2)) p_all') = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := by
   rw [← cmi_symm]; dsimp [p_all']; rw [pc, pc]; rfl
 linarith
lemma t7_Vred {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let J0 := thm7Joint W pQ pW pU pX pXr (fun (_ : U × Xr × Yr × Q) (_ : Fin 1) => (1 : ℝ))
   (0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) ∧ 0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J))
   ∨ thm7MinRate J ≤ thm7MinRate J0 := by
 intro J J0
 by_cases hpos : 0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) ∧ 0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
 · exact Or.inl hpos
 · right
   have hpV0 : iK (fun (_ : U × Xr × Yr × Q) (_ : Fin 1) => (1 : ℝ)) := ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
   have hJ := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
   have hJ0 := t7Pmf hW hpQ hpW hpU hpX hpXr hpV0
   have hdp := t7dp hW hpQ hpW hpU hpX hpXr hpV
   have hcr : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := by
     let pYV := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J
     have hsw : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) = cmi pYV := by
       have : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J =
           push (fun t : X × (Y × V) × (U × Xr × Q) => (eR X t.1, eP Y V t.2.1, eR (U × Xr × Q) t.2.2)) pYV := by
         dsimp [pYV]; rw [pc]; rfl
       rw [this, cmi_equiv]
     rw [hsw, cmi_cr pYV]
     congr 1
     · dsimp [pYV]; rw [pc]; rfl
     · let eC : (Y × (U × Xr × Q)) ≃ (U × Xr × Y × Q) :=
         ⟨fun t => (t.2.1, t.2.2.1, t.1, t.2.2.2), fun t => (t.2.2.1, (t.1, t.2.1, t.2.2.2)), fun _ => rfl, fun _ => rfl⟩
       have : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J =
           push (fun t : X × V × (Y × U × Xr × Q) => (eR X t.1, eR V t.2.1, eC t.2.2)) (push (fun t : X × (Y × V) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) pYV) := by
         dsimp [pYV]; rw [pc, pc]; rfl
       rw [this, cmi_equiv]
   have h_XXrY : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) J =
       push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) J0 :=
     pT7nV W pQ pW pU pX pXr hpV hpV0 (fun s => ((s.2.2.2.1, s.2.2.2.2.1), s.2.2.2.2.2.1, s.1))
   have h_UYr : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) J =
       push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) J0 :=
     pT7nV W pQ pW pU pX pXr hpV hpV0 (fun s => (s.2.2.1, s.2.2.2.2.2.2, (s.2.1, s.2.2.2.2.1, s.1)))
   have h_XrY : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J =
       push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J0 :=
     pT7nV W pQ pW pU pX pXr hpV hpV0 (fun s => (s.2.2.2.2.1, s.2.2.2.2.2.1, (s.2.1, s.1)))
   have h_XY0 : cmi (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J0) = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let eB : (Fin 1 × Y) ≃ Y :=
       { toFun := Prod.snd, invFun := fun y => (0, y), left_inv := fun ⟨v, y⟩ => by simp [Fin.eq_zero v], right_inv := fun _ => rfl }
     have h1 : push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J0 =
         push (fun t : X × (Fin 1 × Y) × (U × Xr × Q) => (eR X t.1, eB t.2.1, eR (U × Xr × Q) t.2.2)) (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J0) := by
       rw [pc]; rfl
     have h2 := pT7nV W pQ pW pU pX pXr hpV hpV0 (fun s => (s.2.2.2.1, s.2.2.2.2.2.1, (s.2.2.1, s.2.2.2.2.1, s.1)))
     rw [h2, h1, cmi_equiv]
   have hV0_1 : cmi (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J0) = 0 := cmi0_u _
   have hV0_2 : cmi (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J0) = 0 := cmi0_u _
   have hnn_YrV : 0 ≤ cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := cmi_nn (pPmf _ hJ)
   have hnn_XrY : 0 ≤ cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) := cmi_nn (pPmf _ hJ)
   have hnn_XY : 0 ≤ cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) := cmi_nn (pPmf _ hJ)
   unfold thm7MinRate
   rw [h_XXrY, h_UYr, h_XrY, h_XY0, hV0_1, hV0_2]
   rw [h_XrY] at hpos hnn_XrY
   rw [hcr] at hpos ⊢
   by_cases h1 : 0 < cmi (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J0)
   · have h2 : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) + cmi (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J0) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) ≤ 0 := by
       by_contra hc; push Not at hc; exact hpos ⟨h1, hc⟩
     simp only [sub_zero, le_min_iff, min_le_iff]
     refine ⟨Or.inl (by linarith), Or.inr (Or.inr (by linarith)), Or.inr (Or.inr (by linarith))⟩
   · have h1_eq : cmi (push (fun t : Q × Wa × U × X × Xr × Y × Yr × Fin 1 => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J0) = 0 := by linarith
     simp only [sub_zero, le_min_iff, min_le_iff]
     refine ⟨Or.inl (by linarith), Or.inr (Or.inr (by linarith)), Or.inr (Or.inr (by linarith))⟩
def STyp {α : Type*} [Fintype α] (P : α → ℝ) {n : ℕ} (δ : ℝ) (a : Fin n → α) : Prop := ∀ x : α, |((univ.filter (fun i : Fin n => a i = x)).card : ℝ) / (n : ℝ) - P x| ≤ δ * P x
lemma styp_mono {α : Type*} [Fintype α] {P : α → ℝ} (hP : ∀ x, 0 ≤ P x) {n : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {a : Fin n → α} (ha : STyp P δ₁ a) : STyp P δ₂ a := fun x => (ha x).trans (mr hδ (hP x))
lemma styp_zero_of_P_zero {α : Type*} [Fintype α] {P : α → ℝ} {n : ℕ} (hn : 0 < n) {δ : ℝ} {a : Fin n → α} (ha : STyp P δ a) {i : Fin n} (h0 : P (a i) = 0) : False := by
 have h1 := ha (a i)
 rw [h0, sub_zero, mul_zero] at h1
 have hcard : 1 ≤ (univ.filter (fun j : Fin n => a j = a i)).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
 have hpos : (0 : ℝ) < ((univ.filter (fun j : Fin n => a j = a i)).card : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hcard) (ncp.mpr hn)
 rw [abs_of_pos hpos] at h1
 linarith
lemma styp_push {α β : Type*} [Fintype α] [Fintype β] {P : α → ℝ} (f : α → β) {n : ℕ} {δ : ℝ} {a : Fin n → α} (ha : STyp P δ a) : STyp (push f P) δ (fun i => f (a i)) := by
 intro y
 have hcard : ((univ.filter (fun i : Fin n => f (a i) = y)).card : ℝ) = ∑ x : α, if f x = y then ((univ.filter (fun i : Fin n => a i = x)).card : ℝ) else 0 := by
   have hnat : (univ.filter (fun i : Fin n => f (a i) = y)).card = ∑ x ∈ univ.filter (fun x : α => f x = y), (univ.filter (fun i : Fin n => a i = x)).card := by
     rw [← Finset.card_biUnion]
     · congr 1; ext i; simp
     · intro x₁ _ x₂ _ hne
       dsimp [Function.onFun]
       rw [Finset.disjoint_left]
       intro i hi₁ hi₂
       simp only [Finset.mem_filter] at hi₁ hi₂
       exact hne (hi₁.2.symm.trans hi₂.2)
   rw [hnat, sum_filter]
   push_cast
   refine sc fun x _ => by split <;> simp
 rw [hcard, Finset.sum_div]
 unfold push
 rw [← sum_sub_distrib, ms]
 calc |∑ x : α, ((if f x = y then ((univ.filter (fun i : Fin n => a i = x)).card : ℝ) else 0) / (n : ℝ) - if f x = y then P x else 0)| ≤ ∑ x : α, |(if f x = y then ((univ.filter (fun i : Fin n => a i = x)).card : ℝ) else 0) / (n : ℝ) - if f x = y then P x else 0| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ x : α, δ * (if f x = y then P x else 0) := by
       refine sl fun x _ => ?_
       by_cases hfx : f x = y
       · simp only [hfx, ite_true]; exact ha x
       · simp [hfx]
noncomputable def cE {Q α : Type*} [Fintype Q] [Fintype α] (pQ : Q → ℝ) (K : Q → α → ℝ) : ℝ := ∑ q : Q, pQ q * ent (K q)
lemma st_pb {Q α : Type*} [Fintype Q] [Fintype α] {pQ : Q → ℝ} (hpQ : ∀ q, 0 ≤ pQ q) {K : Q → α → ℝ} (hK : iK K) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) {q : Fn n Q} {a : Fin n → α} (hqa : STyp (fun p : Q × α => pQ p.1 * K p.1 p.2) δ (fun i => (q i, a i))) : (2 : ℝ) ^ (-(n : ℝ) * (1 + δ) * cE pQ K) ≤ pP K q a ∧ pP K q a ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE pQ K) := by
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 have hKpos : ∀ i : Fin n, 0 < K (q i) (a i) := by
   intro i
   by_contra h; push Not at h
   have h0 : K (q i) (a i) = 0 := le_antisymm h (hK.1 _ _)
   exact styp_zero_of_P_zero hn hqa (i := i) (by simp [h0])
 have hpos : 0 < pP K q a := Finset.prod_pos fun i _ => hKpos i
 have hlog : Real.log (pP K q a) = ∑ p : Q × α, ((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) * (if K p.1 p.2 = 0 then 0 else Real.log (K p.1 p.2)) := by
   unfold pP
   rw [Real.log_prod fun i _ => (hKpos i).ne']
   calc ∑ i : Fin n, Real.log (K (q i) (a i)) = ∑ i : Fin n, ∑ p : Q × α, if (q i, a i) = p then (if K p.1 p.2 = 0 then 0 else Real.log (K p.1 p.2)) else 0 := by
         refine sc fun i _ => ?_
         rw [sum_eq_single (q i, a i)]
         · simp [(hKpos i).ne']
         · intro p _ hp; simp [Ne.symm hp]
         · exact nu
     _ = ∑ p : Q × α, ∑ i : Fin n, if (q i, a i) = p then (if K p.1 p.2 = 0 then 0 else Real.log (K p.1 p.2)) else 0 := scc
     _ = ∑ p : Q × α, ((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) * (if K p.1 p.2 = 0 then 0 else Real.log (K p.1 p.2)) := by
         refine sc fun p _ => ?_
         rw [← sum_filter, sum_const, nsmul_eq_mul]
 have hH : cE pQ K * Real.log 2 = ∑ p : Q × α, (pQ p.1 * K p.1 p.2) * (if K p.1 p.2 = 0 then 0 else -Real.log (K p.1 p.2)) := by
   unfold cE ent
   rw [spt, sm]
   refine sc fun q0 _ => ?_
   rw [mul_assoc, sm, ms]
   refine sc fun a0 _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases h0 : K q0 a0 = 0 <;> simp [h0]; ring
 have hneg_log_nn : ∀ p : Q × α, 0 ≤ (if K p.1 p.2 = 0 then 0 else -Real.log (K p.1 p.2)) := by
   intro p
   by_cases h0 : K p.1 p.2 = 0
   · simp [h0]
   · simp only [h0, ite_false]
     have hle1 : K p.1 p.2 ≤ 1 := by
       calc K p.1 p.2 ≤ ∑ b : α, K p.1 b := single_le_sum (fun b _ => hK.1 p.1 b) (mem_univ p.2)
         _ = 1 := hK.2 p.1
     have hpos' : 0 < K p.1 p.2 := lt_of_le_of_ne (hK.1 _ _) (Ne.symm h0)
     linarith [Real.log_nonpos hpos'.le hle1]
 have hnp : (0 : ℝ) < (n : ℝ) := ncp.mpr hn
 have hlo : -(n : ℝ) * (1 + δ) * (cE pQ K * Real.log 2) ≤ Real.log (pP K q a) := by
   rw [hlog, hH, ms]
   refine sl fun p _ => ?_
   have hp := (abs_le.mp (hqa p)).2
   dsimp only at hp
   have hcnt : ((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) ≤ (n : ℝ) * (1 + δ) * (pQ p.1 * K p.1 p.2) := by
     have hring : δ * (pQ p.1 * K p.1 p.2) + pQ p.1 * K p.1 p.2 = (1 + δ) * (pQ p.1 * K p.1 p.2) := by ring
     have hle := (sub_le_iff_le_add.mp hp).trans_eq hring
     have h1 : ((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) / (n : ℝ) ≤ (1 + δ) * (pQ p.1 * K p.1 p.2) := by
       have hce : (@Finset.filter (Fin n) (fun i => (q i, a i) = p) _ univ).card = (@Finset.filter (Fin n) (fun i => (q i, a i) = p) (Classical.decPred _) univ).card := by
         congr 1; ext i; simp
       rw [hce]; exact hle
     have h2 := (div_le_iff₀ hnp).mp h1
     linarith
   have hnn := hneg_log_nn p
   by_cases h0 : K p.1 p.2 = 0
   · simp [h0]
   · simp only [h0, ite_false] at hnn ⊢
     nlinarith
 have hhi : Real.log (pP K q a) ≤ -(n : ℝ) * (1 - δ) * (cE pQ K * Real.log 2) := by
   rw [hlog, hH, ms]
   refine sl fun p _ => ?_
   have hp := (abs_le.mp (hqa p)).1
   dsimp only at hp
   have hcnt : (n : ℝ) * (1 - δ) * (pQ p.1 * K p.1 p.2) ≤ ((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) := by
     have h1 : (1 - δ) * (pQ p.1 * K p.1 p.2) ≤ ((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) / (n : ℝ) := by
       convert (show (1 - δ) * (pQ p.1 * K p.1 p.2) ≤ _ by
         have : (1 - δ) * (pQ p.1 * K p.1 p.2) = pQ p.1 * K p.1 p.2 - δ * (pQ p.1 * K p.1 p.2) := by ring
         linarith [hp])
     have h2 := (le_div_iff₀ hnp).mp h1
     linarith
   have hnn := hneg_log_nn p
   by_cases h0 : K p.1 p.2 = 0
   · simp [h0]
   · simp only [h0, ite_false] at hnn ⊢
     nlinarith
 constructor
 · have hexp := Real.exp_le_exp.mpr hlo
   rw [Real.exp_log hpos] at hexp
   rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
   convert hexp using 2; ring
 · have hexp := Real.exp_le_exp.mpr hhi
   rw [Real.exp_log hpos] at hexp
   refine hexp.trans_eq ?_
   rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
   congr 1; ring
lemma st_ch {Q α : Type*} [Fintype Q] [Fintype α] {pQ : Q → ℝ} (hpQ : iP pQ) {K : Q → α → ℝ} (hK : iK K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {δ₁ δ₂ : ℝ}, 0 ≤ δ₁ → δ₁ < 1 → 0 < δ₂ → ∀ {q : Fn n Q}, STyp pQ δ₁ q → ∑ a : Fin n → α, (if STyp (fun p : Q × α => pQ p.1 * K p.1 p.2) (δ₁ + δ₂ + δ₁ * δ₂) (fun i => (q i, a i)) then 0 else pP K q a) ≤ C / ((n : ℝ) * (1 - δ₁) * δ₂ ^ 2) := by
 let C : ℝ := ∑ p : Q × α, if pQ p.1 * K p.1 p.2 = 0 then 0 else 1 / (pQ p.1 * (K p.1 p.2) ^ 2)
 have hC_nn : 0 ≤ C := sum_nonneg fun p _ => by
   split; exact le_rfl; exact div_nonneg zero_le_one (mn (hpQ.1 _) (sq_nonneg _))
 refine ⟨C, hC_nn, fun {n} hn {δ₁ δ₂} hδ₁ hδ₁_lt hδ₂ {q} hq => ?_⟩
 have hnp : (0 : ℝ) < (n : ℝ) := ncp.mpr hn
 let badP (p : Q × α) (a : Fin n → α) : Prop := (δ₁ + δ₂ + δ₁ * δ₂) * (pQ p.1 * K p.1 p.2) <
     |((univ.filter (fun i : Fin n => (q i, a i) = p)).card : ℝ) / (n : ℝ) - pQ p.1 * K p.1 p.2|
 have hun : ∑ a : Fin n → α, (if STyp (fun p : Q × α => pQ p.1 * K p.1 p.2) (δ₁ + δ₂ + δ₁ * δ₂) (fun i => (q i, a i)) then 0 else pP K q a) ≤ ∑ p : Q × α, ∑ a : Fin n → α, (if badP p a then pP K q a else 0) := by
   rw [scc]
   refine sl fun a _ => ?_
   by_cases hst : STyp (fun p : Q × α => pQ p.1 * K p.1 p.2) (δ₁ + δ₂ + δ₁ * δ₂) (fun i => (q i, a i))
   · simp only [hst, ite_true]
     exact sum_nonneg fun p _ => by split; exact pP_nn hK.1 q a; exact le_rfl
   · simp only [hst, ite_false]
     unfold STyp at hst; push Not at hst
     obtain ⟨p, hp⟩ := hst
     calc pP K q a = (if badP p a then pP K q a else 0) := by simp [badP, hp]
       _ ≤ ∑ p' : Q × α, (if badP p' a then pP K q a else 0) := single_le_sum (f := fun p' => if badP p' a then pP K q a else 0) (fun p' _ => by split; exact pP_nn hK.1 q a; exact le_rfl) (mem_univ p)
 have htm : ∀ p : Q × α, ∑ a : Fin n → α, (if badP p a then pP K q a else 0) ≤ (if pQ p.1 * K p.1 p.2 = 0 then 0 else 1 / (pQ p.1 * (K p.1 p.2) ^ 2)) / ((n : ℝ) * (1 - δ₁) * δ₂ ^ 2) := by
   intro ⟨q0, a0⟩
   by_cases h0 : pQ q0 * K q0 a0 = 0
   · simp only [h0, ite_true, zero_div]
     refine le_of_eq (sz0 fun a => ?_)
     by_cases hb : badP (q0, a0) a
     · simp only [hb, ite_true]
       dsimp [badP] at hb; rw [h0, sub_zero, mul_zero] at hb
       have hne : (univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).Nonempty := by by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp] at hb; simp at hb
       obtain ⟨i, hi⟩ := hne
       simp only [Finset.mem_filter, mem_univ, true_and, Prod.mk.injEq] at hi
       rcases mul_eq_zero.mp h0 with hq0 | hKa0
       · exact (styp_zero_of_P_zero hn hq (hi.1.symm ▸ hq0)).elim
       · exact Finset.prod_eq_zero (mem_univ i) (by rw [hi.1, hi.2, hKa0])
     · simp [hb]
   · simp only [h0, ite_false]
     have hpq0 : 0 < pQ q0 := lt_of_le_of_ne (hpQ.1 q0) (fun h => h0 (by simp [← h]))
     have hKa0 : 0 < K q0 a0 := lt_of_le_of_ne (hK.1 q0 a0) (fun h => h0 (by simp [← h]))
     let S := univ.filter (fun i : Fin n => q i = q0)
     have hS_lo : (1 - δ₁) * (n : ℝ) * pQ q0 ≤ (S.card : ℝ) := by
       have h1 := (abs_le.mp (hq q0)).1
       have h2 := (le_div_iff₀ hnp).mp (show (1 - δ₁) * pQ q0 ≤ (S.card : ℝ) / (n : ℝ) by linarith)
       linarith
     have hS_hi : (S.card : ℝ) ≤ (1 + δ₁) * (n : ℝ) * pQ q0 := by
       have h1 := (abs_le.mp (hq q0)).2
       have h2 := (div_le_iff₀ hnp).mp (show (S.card : ℝ) / (n : ℝ) ≤ (1 + δ₁) * pQ q0 by linarith)
       linarith
     have hSp : (0 : ℝ) < (S.card : ℝ) := lll (mul_pos (mul_pos (by linarith) hnp) hpq0) hS_lo
     let Z (i : Fin n) (b : α) : ℝ := if i ∈ S then (if b = a0 then 1 else 0) - K q0 a0 else 0
     have hZ_mean : ∀ i : Fin n, ∑ b : α, K (q i) b * Z i b = 0 := by
       intro i
       by_cases hi : i ∈ S
       · have hqi : q i = q0 := (Finset.mem_filter.mp hi).2
         simp only [Z, hi, ite_true, hqi, mul_sub, sum_sub_distrib, ← sm, hK.2 q0, one_mul]
         rw [sum_eq_single a0]
         · simp
         · intro b _ hb; simp [hb]
         · exact nu
       · simp [Z, hi]
     have hZ_var : ∀ i : Fin n, ∑ b : α, K (q i) b * (Z i b * Z i b) ≤ if i ∈ S then 1 else 0 := by
       intro i
       by_cases hi : i ∈ S
       · simp only [hi, ite_true]
         have h1 : ∀ b : α, Z i b * Z i b ≤ 1 := by
           intro b; dsimp [Z]; simp only [hi, ite_true]
           have hK1 : K q0 a0 ≤ 1 := (single_le_sum (fun c _ => hK.1 q0 c) (mem_univ a0)).trans_eq (hK.2 q0)
           by_cases hb : b = a0 <;> simp [hb] <;> nlinarith [hK.1 q0 a0]
         calc ∑ b : α, K (q i) b * (Z i b * Z i b) ≤ ∑ b : α, K (q i) b * 1 := sl fun b _ => ml (h1 b) (hK.1 _ _)
           _ = 1 := by simp [hK.2]
       · simp [Z, hi]
     have hvar : ∑ a : Fin n → α, pP K q a * (∑ i : Fin n, Z i (a i)) ^ 2 ≤ (S.card : ℝ) := by
       have hexpand : ∀ a : Fin n → α, (∑ i : Fin n, Z i (a i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Z i (a i) * Z j (a j) := fun a => by rw [sq, sum_mul_sum]
       simp_rw [hexpand, ms]
       rw [scc]
       calc ∑ i : Fin n, ∑ a : Fin n → α, ∑ j : Fin n, pP K q a * (Z i (a i) * Z j (a j)) = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n → α, pP K q a * (Z i (a i) * Z j (a j)) := sc fun _ _ => scc
         _ ≤ ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) := by
             refine sl fun i _ => ?_
             rw [sum_eq_single i]
             · have hfact : ∑ a : Fin n → α, pP K q a * (Z i (a i) * Z i (a i)) = ∏ k : Fin n, ∑ b : α, K (q k) b * (if k = i then Z i b * Z i b else 1) := by
                 rw [Fintype.prod_sum]
                 refine sc fun a _ => ?_
                 unfold pP
                 have hprod : ∏ k : Fin n, (if k = i then Z i (a k) * Z i (a k) else 1) = Z i (a i) * Z i (a i) := by
                   rw [Finset.prod_eq_single i]
                   · simp
                   · intro k _ hk; simp [hk]
                   · exact nu
                 rw [← hprod, ← prod_mul_distrib]
               rw [hfact, ← Finset.mul_prod_erase _ _ (mem_univ i)]
               have hrest : ∏ k ∈ univ.erase i, ∑ b : α, K (q k) b * (if k = i then Z i b * Z i b else 1) = 1 := by
                 refine p1 fun k hk => ?_
                 have hki : k ≠ i := (mem_erase.mp hk).1
                 simp [hki, hK.2]
               rw [hrest, mul_one]; simp only [ite_true]; exact hZ_var i
             · intro j _ hij
               have hfact : ∑ a : Fin n → α, pP K q a * (Z i (a i) * Z j (a j)) = ∏ k : Fin n, ∑ b : α, K (q k) b * (if k = i then Z i b else if k = j then Z j b else 1) := by
                 rw [Fintype.prod_sum]
                 refine sc fun a _ => ?_
                 unfold pP
                 have hprod : ∏ k : Fin n, (if k = i then Z i (a k) else if k = j then Z j (a k) else 1) = Z i (a i) * Z j (a j) := by
                   rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
                   simp only [ite_true]; congr 1
                   rw [Finset.prod_eq_single j]
                   · simp [hij]
                   · intro k hk hkj; have hki : k ≠ i := (mem_erase.mp hk).1; simp [hki, hkj]
                   · intro h; exact (h (mem_erase.mpr ⟨hij, mem_univ j⟩)).elim
                 rw [← hprod, ← prod_mul_distrib]
               rw [hfact]; exact Finset.prod_eq_zero (mem_univ i) (by simp [hZ_mean i])
             · exact nu
         _ = (S.card : ℝ) := by simp
     have hmarkov : (δ₂ * (S.card : ℝ) * K q0 a0) ^ 2 * ∑ a : Fin n → α, (if badP (q0, a0) a then pP K q a else 0) ≤ ∑ a : Fin n → α, pP K q a * (∑ i : Fin n, Z i (a i)) ^ 2 := by
       rw [ms]
       refine sl fun a _ => ?_
       by_cases hb : badP (q0, a0) a
       · simp only [hb, ite_true]
         have hZ_sum : ∑ i : Fin n, Z i (a i) = ((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) - (S.card : ℝ) * K q0 a0 := by
           have h1 : ∑ i : Fin n, Z i (a i) = ∑ i ∈ S, ((if a i = a0 then (1 : ℝ) else 0) - K q0 a0) := by
             rw [sum_filter]
             refine sc fun i _ => by by_cases hi : q i = q0 <;> simp [Z, S, hi]
           rw [h1, sum_sub_distrib, sum_const, nsmul_eq_mul]
           congr 1
           have hfilt : (univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))) = S.filter (fun i : Fin n => a i = a0) := by
             ext i; simp [S]
           rw [hfilt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
         have hgt : δ₂ * (S.card : ℝ) * K q0 a0 < |∑ i : Fin n, Z i (a i)| := by
           by_contra hle; push Not at hle
           rw [hZ_sum] at hle
           have htri : |((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) / (n : ℝ) - pQ q0 * K q0 a0| ≤ (δ₁ + δ₂ + δ₁ * δ₂) * (pQ q0 * K q0 a0) := by
             have hsplit : ((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) / (n : ℝ) - pQ q0 * K q0 a0 = (((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) - (S.card : ℝ) * K q0 a0) / (n : ℝ) + ((S.card : ℝ) / (n : ℝ) - pQ q0) * K q0 a0 := by
               field_simp [hnp.ne']; ring
             rw [hsplit]
             calc |(((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) - (S.card : ℝ) * K q0 a0) / (n : ℝ) + ((S.card : ℝ) / (n : ℝ) - pQ q0) * K q0 a0| ≤ |(((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) - (S.card : ℝ) * K q0 a0) / (n : ℝ)| +
                   |((S.card : ℝ) / (n : ℝ) - pQ q0) * K q0 a0| := abs_add_le _ _
               _ = |((univ.filter (fun i : Fin n => (q i, a i) = (q0, a0))).card : ℝ) - (S.card : ℝ) * K q0 a0| / (n : ℝ) +
                   |(S.card : ℝ) / (n : ℝ) - pQ q0| * K q0 a0 := by
                   rw [abs_div, abs_of_pos hnp, abs_mul, abs_of_pos hKa0]
               _ ≤ (δ₂ * (S.card : ℝ) * K q0 a0) / (n : ℝ) + (δ₁ * pQ q0) * K q0 a0 := by gcongr; exact hq q0
               _ ≤ (δ₂ * ((1 + δ₁) * (n : ℝ) * pQ q0) * K q0 a0) / (n : ℝ) + (δ₁ * pQ q0) * K q0 a0 := by gcongr
               _ = (δ₁ + δ₂ + δ₁ * δ₂) * (pQ q0 * K q0 a0) := by field_simp [hnp.ne']; ring
           dsimp [badP] at hb; linarith
         have hsq : (δ₂ * (S.card : ℝ) * K q0 a0) ^ 2 ≤ (∑ i : Fin n, Z i (a i)) ^ 2 := by
           have hnn : 0 ≤ δ₂ * (S.card : ℝ) * K q0 a0 := by positivity
           nlinarith [sq_abs (∑ i : Fin n, Z i (a i)), abs_nonneg (∑ i : Fin n, Z i (a i))]
         calc (δ₂ * (S.card : ℝ) * K q0 a0) ^ 2 * pP K q a = pP K q a * (δ₂ * (S.card : ℝ) * K q0 a0) ^ 2 := mul_comm _ _
           _ ≤ pP K q a * (∑ i : Fin n, Z i (a i)) ^ 2 := ml hsq (pP_nn hK.1 q a)
       · simp only [hb, ite_false, mul_zero]
         exact mn (pP_nn hK.1 q a) (sq_nonneg _)
     have hcomb := hmarkov.trans hvar
     have hden_pos : 0 < (δ₂ * (S.card : ℝ) * K q0 a0) ^ 2 := by positivity
     have h1 : ∑ a : Fin n → α, (if badP (q0, a0) a then pP K q a else 0) ≤ 1 / ((S.card : ℝ) * (K q0 a0) ^ 2 * δ₂ ^ 2) := by
       rw [le_div_iff₀ (by positivity)]
       have : (∑ a : Fin n → α, if badP (q0, a0) a then pP K q a else 0) * ((S.card : ℝ) * (K q0 a0) ^ 2 * δ₂ ^ 2) * (S.card : ℝ) = (δ₂ * (S.card : ℝ) * K q0 a0) ^ 2 * ∑ a : Fin n → α, (if badP (q0, a0) a then pP K q a else 0) := by ring
       nlinarith
     refine h1.trans ?_
     rw [div_div]
     refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
     have h1md : 0 < 1 - δ₁ := by linarith
     have hmul : (1 - δ₁) * (n : ℝ) * pQ q0 * ((K q0 a0) ^ 2 * δ₂ ^ 2) ≤ (S.card : ℝ) * ((K q0 a0) ^ 2 * δ₂ ^ 2) := mr hS_lo (by positivity)
     linarith
 calc ∑ a : Fin n → α, (if STyp (fun p : Q × α => pQ p.1 * K p.1 p.2) (δ₁ + δ₂ + δ₁ * δ₂) (fun i => (q i, a i)) then 0 else pP K q a) ≤ ∑ p : Q × α, ∑ a : Fin n → α, (if badP p a then pP K q a else 0) := hun
   _ ≤ ∑ p : Q × α, (if pQ p.1 * K p.1 p.2 = 0 then 0 else 1 / (pQ p.1 * (K p.1 p.2) ^ 2)) / ((n : ℝ) * (1 - δ₁) * δ₂ ^ 2) := sl fun p _ => htm p
   _ = C / ((n : ℝ) * (1 - δ₁) * δ₂ ^ 2) := by rw [← Finset.sum_div]
lemma st_ts {Q : Type*} [Fintype Q] {pQ : Q → ℝ} (hpQ : iP pQ) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∃ q : Fn n Q, STyp pQ δ q := by
 have : Nonempty Q := iP_ne hpQ
 let k := efa Q
 have hk : 0 < k := Fintype.card_pos
 let e : Q ≃ Fin k := Fintype.equivFin Q
 have hj0_ex : ∃ j0 : Fin k, 0 < pQ (e.symm j0) := by
   by_contra h; push Not at h
   have hsum0 : ∑ j : Fin k, pQ (e.symm j) = 0 := sz0 fun j => le_antisymm (h j) (hpQ.1 _)
   rw [Equiv.sum_comp e.symm, hpQ.2] at hsum0; linarith
 obtain ⟨j0, hj0_pos⟩ := hj0_ex
 let posSet := univ.filter (fun x : Q => 0 < pQ x)
 have hpos_ne : posSet.Nonempty := ⟨e.symm j0, Finset.mem_filter.mpr ⟨mem_univ _, hj0_pos⟩⟩
 obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := posSet.exists_min_image pQ hpos_ne
 have hpmin : 0 < pQ xmin := (Finset.mem_filter.mp hxmin_mem).2
 obtain ⟨N0, hN0⟩ := exists_nat_gt (((k : ℝ) + 1) / (δ * pQ xmin))
 refine ⟨max N0 1, by omega, fun n hn => ?_⟩
 have hnp : 0 < n := by omega
 have hn_gt : ((k : ℝ) + 1) / (δ * pQ xmin) < (n : ℝ) := lll hN0 (by exact_mod_cast le_trans (le_max_left _ _) hn)
 let c : Fin k → ℕ := fun j => Nat.floor ((n : ℝ) * pQ (e.symm j))
 have hc_le : ∀ j : Fin k, (c j : ℝ) ≤ (n : ℝ) * pQ (e.symm j) := fun j => Nat.floor_le (mn (ncn n) (hpQ.1 _))
 have hc_gt : ∀ j : Fin k, (n : ℝ) * pQ (e.symm j) - 1 < (c j : ℝ) := fun j => Nat.sub_one_lt_floor _
 have hsum_c_le : ∑ j : Fin k, c j ≤ n := by
   have h1 : ((∑ j : Fin k, c j : ℕ) : ℝ) ≤ (n : ℝ) := by
     push_cast
     calc ∑ j : Fin k, (c j : ℝ) ≤ ∑ j : Fin k, (n : ℝ) * pQ (e.symm j) := sl fun j _ => hc_le j
       _ = (n : ℝ) * ∑ j : Fin k, pQ (e.symm j) := (ms _ _ _).symm
       _ = (n : ℝ) := by rw [Equiv.sum_comp e.symm, hpQ.2, mul_one]
   exact_mod_cast h1
 have hsum_c_gt : (n : ℝ) - (k : ℝ) < ((∑ j : Fin k, c j : ℕ) : ℝ) := by
   push_cast
   calc (n : ℝ) - (k : ℝ) = ∑ j : Fin k, ((n : ℝ) * pQ (e.symm j) - 1) := by rw [sum_sub_distrib, ← ms, Equiv.sum_comp e.symm, hpQ.2, mul_one]; simp [k]
     _ < ∑ j : Fin k, (c j : ℝ) := Finset.sum_lt_sum_of_nonempty univ_nonempty fun j _ => hc_gt j
 let rem := n - ∑ j : Fin k, c j
 let parts : List Q := (List.finRange k).flatMap (fun j => List.replicate (c j) (e.symm j)) ++ List.replicate rem (e.symm j0)
 have hlen : parts.length = n := by
   have h1 : ((List.finRange k).flatMap (fun j => List.replicate (c j) (e.symm j))).length = ∑ j : Fin k, c j := by rw [List.length_flatMap]; simp [Fin.sum_univ_def]
   simp [parts, h1, rem, Nat.add_sub_of_le hsum_c_le]
 let q : Fn n Q := fun i => parts.get (i.cast hlen.symm)
 let cnt : Q → ℕ := fun x => c (e x) + if e x = j0 then rem else 0
 refine ⟨q, fun x => ?_⟩
 have hcard_eq : ((univ.filter (fun i : Fin n => q i = x)).card : ℝ) = (cnt x : ℝ) := by
   let f : Q → ℝ := fun y => if y = x then 1 else 0
   have h1 : ∑ i : Fin n, f (q i) = (parts.map f).sum := by
     have hfin : ∑ i : Fin n, f (q i) = ∑ i : Fin parts.length, f (parts.get i) := Fintype.sum_equiv (finCongr hlen.symm) _ _ fun _ => rfl
     rw [hfin, Fin.sum_univ_def]; congr 1
     apply List.ext_get (by simp); intro i _ _; simp
   have h2 : ∑ i : Fin n, f (q i) = ((univ.filter (fun i : Fin n => q i = x)).card : ℝ) := by simp [f, sum_ite]
   rw [← h2, h1]
   have hsum_fm : ∀ (l : List (Fin k)), (l.flatMap (fun j => List.replicate (c j) (f (e.symm j)))).sum = (l.map (fun j => (c j : ℝ) * f (e.symm j))).sum := by
     intro l; induction l with | nil => simp | cons a t ih => simp [ih]
   simp only [parts, List.map_append, List.sum_append, List.map_flatMap, List.map_replicate, List.sum_replicate, nsmul_eq_mul, hsum_fm]
   have hflat : ((List.finRange k).map (fun j => (c j : ℝ) * f (e.symm j))).sum = ∑ j : Fin k, (c j : ℝ) * f (e.symm j) := (Fin.sum_univ_def _).symm
   rw [hflat, sum_eq_single (e x)]
   · simp only [Equiv.symm_apply_apply, f, ite_true, mul_one, cnt, Nat.cast_add]
     by_cases hxj : e x = j0
     · have : e.symm j0 = x := by rw [← hxj, Equiv.symm_apply_apply]
       simp [hxj, this]
     · have : e.symm j0 ≠ x := fun h => hxj (by rw [← h, Equiv.apply_symm_apply])
       simp [hxj, this]
   · intro j _ hj
     have : e.symm j ≠ x := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
     simp [f, this]
   · intro h; exact (h (mem_univ (e x))).elim
 rw [hcard_eq]
 by_cases hpx : pQ x = 0
 · have hxj : e x ≠ j0 := fun h => by
     have : x = e.symm j0 := by rw [← h, Equiv.symm_apply_apply]
     rw [this] at hpx; linarith
   have hcx : c (e x) = 0 := by dsimp [c]; simp [hpx]
   simp [cnt, hxj, hcx, hpx]
 · have hpx_pos : 0 < pQ x := lt_of_le_of_ne (hpQ.1 x) (Ne.symm hpx)
   have hpx_ge : pQ xmin ≤ pQ x := hxmin_le x (Finset.mem_filter.mpr ⟨mem_univ x, hpx_pos⟩)
   have hn_r : (0 : ℝ) < (n : ℝ) := ncp.mpr hnp
   have hrem : (rem : ℝ) ≤ (k : ℝ) := by
     have h1 : (rem : ℝ) = (n : ℝ) - ((∑ j : Fin k, c j : ℕ) : ℝ) := by dsimp [rem]; rw [Nat.cast_sub hsum_c_le]
     linarith
   have hlo : (n : ℝ) * pQ x - 1 ≤ (cnt x : ℝ) := by
     dsimp [cnt]
     have := hc_gt (e x); simp only [Equiv.symm_apply_apply] at this
     have : (0 : ℝ) ≤ ((if e x = j0 then rem else 0 : ℕ) : ℝ) := ncn _
     rw [Nat.cast_add]; linarith
   have hhi : (cnt x : ℝ) ≤ (n : ℝ) * pQ x + (k : ℝ) := by
     dsimp [cnt]
     have := hc_le (e x); simp only [Equiv.symm_apply_apply] at this
     have hite : ((if e x = j0 then rem else 0 : ℕ) : ℝ) ≤ (k : ℝ) := by by_cases hxj : e x = j0 <;> simp [hxj, hrem]
     rw [Nat.cast_add]; linarith
   have hdiff : |(cnt x : ℝ) / (n : ℝ) - pQ x| ≤ ((k : ℝ) + 1) / (n : ℝ) := by
     have hmul_abs : |(cnt x : ℝ) - (n : ℝ) * pQ x| ≤ (k : ℝ) + 1 := by rw [abs_le]; constructor <;> linarith
     have heq : (cnt x : ℝ) / (n : ℝ) - pQ x = ((cnt x : ℝ) - (n : ℝ) * pQ x) / (n : ℝ) := by field_simp [hn_r.ne']
     rw [heq, abs_div, abs_of_pos hn_r]
     exact div_le_div_of_nonneg_right hmul_abs hn_r.le
   refine hdiff.trans ?_
   rw [div_le_iff₀ hn_r]
   have h1 := (div_lt_iff₀ (mul_pos hδ hpmin)).mp hn_gt
   nlinarith
lemma st_cov {Q α β : Type*} [Fintype Q] [Fintype α] [Fintype β] {pQ : Q → ℝ} (hpQ : ∀ q, 0 ≤ pQ q) {K_A : Q → α → ℝ} (hKA : iK K_A) {K_joint : Q → α × β → ℝ} (hKj : iK K_joint) {K_B : Q → β → ℝ} (hKB : ∀ q b, K_B q b = ∑ a : α, K_joint q (a, b)) (hKA_marg : ∀ q a, K_A q a = ∑ b : β, K_joint q (a, b)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (L : ℕ) :
   let good (b : Fin n → β) (a : Fin n → α) : Prop := STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, (a i, b i)))
   let pM (b : Fin n → β) : ℝ := ∑ a : Fin n → α, if good b a then 0 else pP K_A q a
   ∑ b : Fin n → β, pP K_B q b * (pM b) ^ L ≤ (∑ b : Fin n → β, if STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i)) then 0 else pP K_B q b) + 2 * (∑ ab : Fin n → α × β, if STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, ab i)) then 0 else pP K_joint q ab) + Real.exp (-(L : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ) * cE pQ K_A + (1 + δ) * cE pQ K_B - (1 - δ) * cE pQ K_joint))) := by
 intro good pM
 have h2pos : (0 : ℝ) < 2 := by norm_num
 have hKB_k : iK K_B := ⟨fun q b => by rw [hKB]; exact sum_nonneg fun a _ => hKj.1 q (a, b), fun q => by simp_rw [hKB]; rw [scc]; simpa [spt] using hKj.2 q⟩
 have hp_miss_le1 : ∀ b, 0 ≤ pM b ∧ pM b ≤ 1 := by
   intro b
   refine ⟨sum_nonneg fun a _ => by split; exact le_rfl; exact pP_nn hKA.1 q a, ?_⟩
   calc pM b ≤ ∑ a : Fin n → α, pP K_A q a := sl fun a _ => by split; exact pP_nn hKA.1 q a; exact le_rfl
     _ = 1 := pP_s1 hKA q
 have hgood_A : ∀ {b a}, good b a → STyp (fun p : Q × α => pQ p.1 * K_A p.1 p.2) δ (fun i => (q i, a i)) := by
   intro b a hba
   have hpush := styp_push (fun p : Q × α × β => (p.1, p.2.1)) hba
   have heq : push (fun p : Q × α × β => (p.1, p.2.1)) (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) = (fun p : Q × α => pQ p.1 * K_A p.1 p.2) := by
     ext ⟨q0, a0⟩; unfold push; rw [spt, sum_eq_single q0]
     · rw [spt, sum_eq_single a0]
       · simp [hKA_marg, ms]
       · intro a' _ ha'; exact sz0 fun _ => by simp [ha']
       · exact nu
     · intro q' _ hq'; exact sz0 fun _ => by simp [hq']
     · exact nu
   rw [heq] at hpush; exact hpush
 let jointMiss (b : Fin n → β) : ℝ := ∑ a : Fin n → α, if good b a then 0 else pP K_joint q (fun i => (a i, b i))
 have hjointMiss_sum : ∑ b : Fin n → β, jointMiss b = ∑ ab : Fin n → α × β, if STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, ab i)) then 0 else pP K_joint q ab := by
   let e : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
     ⟨fun f => (fun i => (f i).1, fun i => (f i).2), fun p i => (p.1 i, p.2 i), fun _ => rfl, fun _ => rfl⟩
   rw [← Equiv.sum_comp e.symm, spt, scc]; rfl
 let rateExp : ℝ := (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ) * cE pQ K_A + (1 + δ) * cE pQ K_B - (1 - δ) * cE pQ K_joint))
 have hpt : ∀ b : Fin n → β, pP K_B q b * (pM b) ^ L ≤ (if STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i)) then 0 else pP K_B q b) + 2 * jointMiss b + pP K_B q b * Real.exp (-(L : ℝ) / 2 * rateExp) := by
   intro b
   have hpb_nn : 0 ≤ pP K_B q b := pP_nn hKB_k.1 q b
   have hjm_nn : 0 ≤ jointMiss b := sum_nonneg fun a _ => by split; exact le_rfl; exact pP_nn hKj.1 q _
   by_cases hb : STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i))
   · simp only [hb, ite_true, zero_add]
     by_cases hbad : pP K_B q b / 2 < jointMiss b
     · have h1 : (pM b) ^ L ≤ 1 := pow_le_one₀ (hp_miss_le1 b).1 (hp_miss_le1 b).2
       have h2 : pP K_B q b * (pM b) ^ L ≤ pP K_B q b := (ml h1 hpb_nn).trans_eq (mul_one _)
       have h3 : 0 ≤ pP K_B q b * Real.exp (-(L : ℝ) / 2 * rateExp) := mn hpb_nn (Real.exp_pos _).le
       linarith
     · push Not at hbad
       have hsum_ab : ∑ a : Fin n → α, pP K_joint q (fun i => (a i, b i)) = pP K_B q b := by unfold pP; simp_rw [hKB]; exact (Fintype.prod_sum (fun i a => K_joint (q i) (a, b i))).symm
       have hgood_joint : pP K_B q b / 2 ≤ ∑ a : Fin n → α, if good b a then pP K_joint q (fun i => (a i, b i)) else 0 := by
         have hsplit : (∑ a : Fin n → α, if good b a then pP K_joint q (fun i => (a i, b i)) else 0) + jointMiss b = pP K_B q b := by
           rw [← hsum_ab, ← sum_add_distrib]
           refine sc fun a _ => by by_cases h : good b a <;> simp [h]
         linarith
       let p_hit : ℝ := ∑ a : Fin n → α, if good b a then pP K_A q a else 0
       have hp_miss_eq : pM b = 1 - p_hit := by
         have hsplit : p_hit + pM b = 1 := by
           rw [← pP_s1 hKA q]
           dsimp [p_hit, pM]; rw [← sum_add_distrib]
           refine sc fun a _ => by by_cases h : good b a <;> simp [h]
         linarith
       have hp_hit_ge : rateExp / 2 ≤ p_hit := by
         have hratio : ∀ a : Fin n → α, (2 : ℝ) ^ ((n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A)) * (if good b a then pP K_joint q (fun i => (a i, b i)) else 0) ≤ (if good b a then pP K_A q a else 0) := by
           intro a
           by_cases ha : good b a
           · simp only [ha, ite_true]
             have h1 := (st_pb hpQ hKA hn hδ (hgood_A ha)).1
             have h2 := (st_pb hpQ hKj hn hδ ha).2
             have hmul := ml h2 (Real.rpow_pos_of_pos h2pos ((n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A))).le
             rw [← Real.rpow_add h2pos] at hmul
             have hexp : (n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A) + -(n : ℝ) * (1 - δ) * cE pQ K_joint = -(n : ℝ) * (1 + δ) * cE pQ K_A := by ring
             rw [hexp] at hmul
             exact hmul.trans h1
           · simp [ha]
         calc rateExp / 2 = (2 : ℝ) ^ ((n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A)) * ((2 : ℝ) ^ (-(n : ℝ) * (1 + δ) * cE pQ K_B) / 2) := by dsimp [rateExp]; rw [← mul_div_assoc, ← Real.rpow_add h2pos]; congr 2; ring
           _ ≤ (2 : ℝ) ^ ((n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A)) * (pP K_B q b / 2) := by gcongr; exact (st_pb hpQ hKB_k hn hδ hb).1
           _ ≤ (2 : ℝ) ^ ((n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A)) * (∑ a : Fin n → α, if good b a then pP K_joint q (fun i => (a i, b i)) else 0) := ml hgood_joint (Real.rpow_pos_of_pos h2pos _).le
           _ = ∑ a : Fin n → α, (2 : ℝ) ^ ((n : ℝ) * ((1 - δ) * cE pQ K_joint - (1 + δ) * cE pQ K_A)) * (if good b a then pP K_joint q (fun i => (a i, b i)) else 0) := ms _ _ _
           _ ≤ p_hit := sl fun a _ => hratio a
       have hpow_exp : (pM b) ^ L ≤ Real.exp (-(L : ℝ) / 2 * rateExp) := by
         have h1 : pM b ≤ Real.exp (-p_hit) := by rw [hp_miss_eq]; linarith [Real.add_one_le_exp (-p_hit)]
         calc (pM b) ^ L ≤ (Real.exp (-p_hit)) ^ L := pow_le_pow_left₀ (hp_miss_le1 b).1 h1 L
           _ = Real.exp ((L : ℝ) * (-p_hit)) := by rw [← Real.exp_nat_mul]
           _ ≤ Real.exp (-(L : ℝ) / 2 * rateExp) := by
               apply Real.exp_le_exp.mpr
               have hL_nn : (0 : ℝ) ≤ (L : ℝ) := ncn L
               nlinarith
       have hmul := ml hpow_exp hpb_nn
       linarith
   · simp only [hb, ite_false]
     have h1 : (pM b) ^ L ≤ 1 := pow_le_one₀ (hp_miss_le1 b).1 (hp_miss_le1 b).2
     have h2 : pP K_B q b * (pM b) ^ L ≤ pP K_B q b := (ml h1 hpb_nn).trans_eq (mul_one _)
     have h3 : 0 ≤ pP K_B q b * Real.exp (-(L : ℝ) / 2 * rateExp) := mn hpb_nn (Real.exp_pos _).le
     linarith
 calc ∑ b : Fin n → β, pP K_B q b * (pM b) ^ L ≤ ∑ b : Fin n → β, ((if STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i)) then 0 else pP K_B q b) + 2 * jointMiss b + pP K_B q b * Real.exp (-(L : ℝ) / 2 * rateExp)) := sl fun b _ => hpt b
   _ = (∑ b : Fin n → β, if STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i)) then 0 else pP K_B q b) + 2 * (∑ b : Fin n → β, jointMiss b) + (∑ b : Fin n → β, pP K_B q b) * Real.exp (-(L : ℝ) / 2 * rateExp) := by simp_rw [sum_add_distrib, ← ms, ← sm]
   _ = (∑ b : Fin n → β, if STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i)) then 0 else pP K_B q b) + 2 * (∑ ab : Fin n → α × β, if STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, ab i)) then 0 else pP K_joint q ab) + Real.exp (-(L : ℝ) / 2 * rateExp) := by
       rw [hjointMiss_sum, pP_s1 hKB_k q, one_mul]
lemma cE_sub {Q α : Type*} [Fintype Q] [Fintype α] {pQ : Q → ℝ} (hpQ : iP pQ) {K : Q → α → ℝ} (hK : iK K) : cE pQ K = ent (fun p : Q × α => pQ p.1 * K p.1 p.2) - ent pQ := by
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 suffices h : cE pQ K * Real.log 2 = ent (fun p : Q × α => pQ p.1 * K p.1 p.2) * Real.log 2 - ent pQ * Real.log 2 by nlinarith
 have h1 : cE pQ K * Real.log 2 = ∑ q : Q, ∑ a : α, if pQ q * K q a = 0 then 0 else -(pQ q * K q a * Real.log (K q a)) := by
   unfold cE ent
   rw [sm]
   refine sc fun q _ => ?_
   rw [mul_assoc, sm, ms]
   refine sc fun a _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases h0 : pQ q * K q a = 0
   · simp only [h0, ite_true]
     rcases mul_eq_zero.mp h0 with hq | hka
     · simp [hq]
     · simp [hka]
   · simp only [h0, ite_false]; ring
 have h2 : ent (fun p : Q × α => pQ p.1 * K p.1 p.2) * Real.log 2 = ∑ q : Q, ∑ a : α, if pQ q * K q a = 0 then 0 else -(pQ q * K q a * (Real.log (pQ q) + Real.log (K q a))) := by
   unfold ent; rw [spt, sm]
   refine sc fun q _ => ?_
   rw [sm]
   refine sc fun a _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases h0 : pQ q * K q a = 0
   · simp [h0]
   · simp only [h0, ite_false]
     have hq : pQ q ≠ 0 := fun h => h0 (by simp [h])
     have hka : K q a ≠ 0 := fun h => h0 (by simp [h])
     rw [Real.log_mul hq hka]; ring
 have h3 : ent pQ * Real.log 2 = ∑ q : Q, ∑ a : α, if pQ q * K q a = 0 then 0 else -(pQ q * K q a * Real.log (pQ q)) := by
   unfold ent; rw [sm]
   refine sc fun q _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases hq : pQ q = 0
   · simp [hq]
   · rw [neg_mul]
     calc -(pQ q * Real.log (pQ q)) = -(pQ q * Real.log (pQ q)) * (∑ a : α, K q a) := by rw [hK.2 q, mul_one]
       _ = ∑ a : α, -(pQ q * K q a * Real.log (pQ q)) := by rw [ms]; refine sc fun a _ => by ring
       _ = ∑ a : α, if pQ q * K q a = 0 then 0 else -(pQ q * K q a * Real.log (pQ q)) := by
           refine sc fun a _ => ?_
           by_cases hka : K q a = 0 <;> simp [hq, hka]
 rw [h1, h2, h3, ← sum_sub_distrib]
 refine sc fun q _ => ?_
 rw [← sum_sub_distrib]
 refine sc fun a _ => ?_
 by_cases h0 : pQ q * K q a = 0 <;> simp [h0]; ring
lemma exists_le_of_pmf_sum_le {α : Type*} [Fintype α] {p : α → ℝ} (hp : iP p) {f : α → ℝ} {c : ℝ} (h : ∑ a : α, p a * f a ≤ c) : ∃ a : α, f a ≤ c := by
 by_contra hall; push Not at hall
 have hgt : c < ∑ a : α, p a * f a := by
   have hne : ∃ a : α, 0 < p a := by
     by_contra h0; push Not at h0
     have : ∑ a : α, p a = 0 := sz0 fun a => le_antisymm (h0 a) (hp.1 a)
     linarith [hp.2]
   obtain ⟨a0, ha0⟩ := hne
   calc c = ∑ a : α, p a * c := by rw [← sm, hp.2, one_mul]
     _ < ∑ a : α, p a * f a := Finset.sum_lt_sum (fun a _ => ml (hall a).le (hp.1 a)) ⟨a0, mem_univ a0, mul_lt_mul_of_pos_left (hall a0) ha0⟩
 linarith
private lemma block_idx_lt {B n : ℕ} (b : Fin (B + 1)) (t : Fin n) : b.1 * n + t.1 < (B + 1) * n := by
 have h1 : (b.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n b.2
 rw [Nat.succ_mul] at h1
 omega
def bPE (α : Type*) (B n rem : ℕ) : (Fin ((B + 1) * n + rem) → α) ≃ (Fin (B + 1) → Fin n → α) × (Fin rem → α) where
 toFun f := (fun b t => f ⟨b.1 * n + t.1, Nat.lt_of_lt_of_le (block_idx_lt b t) (Nat.le_add_right _ _)⟩, fun r => f ⟨(B + 1) * n + r.1, by omega⟩)
 invFun p i := if h : i.1 < (B + 1) * n then
     have hn : 0 < n := by by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at h
     p.1 ⟨i.1 / n, Nat.div_lt_of_lt_mul (by linarith [mul_comm (B + 1) n])⟩ ⟨i.1 % n, Nat.mod_lt _ hn⟩
   else p.2 ⟨i.1 - (B + 1) * n, by omega⟩
 left_inv f := by
   ext i
   by_cases h : i.1 < (B + 1) * n
   · simp only [h, dite_true]
     congr 1; apply Fin.ext; dsimp
     have := Nat.div_add_mod i.1 n
     linarith [mul_comm (i.1 / n) n]
   · simp only [h, dite_false]
     congr 1; apply Fin.ext; dsimp; omega
 right_inv p := by
   refine Prod.ext (funext fun b => funext fun t => ?_) (funext fun r => ?_)
   · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
     have hlt : b.1 * n + t.1 < (B + 1) * n := block_idx_lt b t
     simp only [hlt, dite_true]
     have hdiv : (b.1 * n + t.1) / n = b.1 := by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt t.2, add_zero]
     have hmod : (b.1 * n + t.1) % n = t.1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
     have hb' : (⟨(b.1 * n + t.1) / n, Nat.div_lt_of_lt_mul (by linarith [mul_comm (B + 1) n])⟩ : Fin (B + 1)) = b := Fin.ext hdiv
     have ht' : (⟨(b.1 * n + t.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = t := Fin.ext hmod
     rw [hb', ht']
   · have hge : ¬ ((B + 1) * n + r.1 < (B + 1) * n) := by omega
     simp only [hge, dite_false]
     exact congrArg p.2 (Fin.ext (by dsimp; omega))
lemma prod_blockPad {B n rem : ℕ} (f : Fin ((B + 1) * n + rem) → ℝ) : ∏ i : Fin ((B + 1) * n + rem), f i = (∏ b : Fin (B + 1), ∏ t : Fin n, f ⟨b.1 * n + t.1, Nat.lt_of_lt_of_le (block_idx_lt b t) (Nat.le_add_right _ _)⟩) * (∏ r : Fin rem, f ⟨(B + 1) * n + r.1, by omega⟩) := by
 rw [Fin.prod_univ_add]
 congr 1
 rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
 refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun t _ => ?_
 exact congrArg f (Fin.ext (by simp [finProdFinEquiv]; ring))
private def rSA {Yr CB : Type*} {B n M1 K : ℕ} (hM1 : 0 < M1) (hK : 0 < K) (rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K) (cbs : Fin (B + 1) → CB) (yrB : Fin (B + 1) → Fn n Yr) : ℕ → Fin M1 × Fin K
 | 0 => (⟨0, hM1⟩, ⟨0, hK⟩)
 | b + 1 =>
   let st := rSA hM1 hK rE cbs yrB b
   if h : b < B + 1 then rE (cbs ⟨b, h⟩) st.1 st.2 (yrB ⟨b, h⟩) else st
private lemma relayStateAux_cong {Yr CB : Type*} {B n M1 K : ℕ} (hM1 : 0 < M1) (hK : 0 < K) (rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K) {c1 c2 : Fin (B + 1) → CB} {y1 y2 : Fin (B + 1) → Fn n Yr} (j : ℕ) (h : ∀ r : Fin (B + 1), r.1 < j → c1 r = c2 r ∧ y1 r = y2 r) : rSA hM1 hK rE c1 y1 j = rSA hM1 hK rE c2 y2 j := by
 induction j with
 | zero => rfl
 | succ j ih =>
   simp only [rSA, ih fun r hr => h r (Nat.lt_succ_of_lt hr)]
   split
   · next hj =>
     obtain ⟨hc, hy⟩ := h ⟨j, hj⟩ (Nat.lt_succ_self j)
     rw [hc, hy]
   · rfl
lemma bm_comp {X Xr Y Yr CB : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype CB] [Nonempty X] [Nonempty Xr] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {B n rem M1 M2 K : ℕ} (hB : 2 ≤ B) (hn : 0 < n) (hM1 : 0 < M1) (hM2 : 0 < M2) (hK : 0 < K) {cP : CB → ℝ} (hcP : iP cP) (tx : CB → Fin M1 → Fin M1 → Fin M2 → Fn n X) (rtx : CB → Fin M1 → Fin K → Fn n Xr) (rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K) (dec1 : CB → Fin M1 → Fin K → (Fn n Y) → Fin M1 × Fin M2) (dec2 : CB → Fin M1 → (Fn n Y) → Fin K) {η : ℝ} (hbl : ∀ (a0 : Fin M1) (k0 : Fin K) (a1 : Fin M1) (a2 : Fin M2), ∑ cb : CB, cP cb * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then 0 else ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i)) ≤ η) :
   let N := (B + 1) * n + rem
   let M := (M1 * M2) ^ (B - 1)
   ∃ (enc : Fin M → Fin N → X) (relay : ∀ i : Fin N, (Fin i.1 → Yr) → Xr) (dec : (Fin N → Y) → Fin M), ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dec y ≠ m then ∏ i : Fin N, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ ((B + 1 : ℕ) : ℝ) * η := by
 intro N M
 let x0 : X := Classical.arbitrary X
 let xr0 : Xr := Classical.arbitrary Xr
 have hneCB : Nonempty CB := iP_ne hcP
 have hneYYr : Nonempty (Y × Yr) := iK_ne hW
 let cb0 : CB := Classical.choice hneCB
 let y0 : Y := (Classical.choice hneYYr).1
 let yr0 : Yr := (Classical.choice hneYYr).2
 let Msg := Fin (B - 1) → Fin M1 × Fin M2
 have hcardMsg : efa Msg = M := by simp [Msg, M, Fintype.card_fun, Fintype.card_prod]
 let eMsg : Fin M ≃ Msg := (Fintype.equivFinOfCardEq hcardMsg).symm
 let m1o (msg : Msg) (b : ℕ) : Fin M1 := if h : b < B - 1 then (msg ⟨b, h⟩).1 else ⟨0, hM1⟩
 let m2o (msg : Msg) (b : ℕ) : Fin M2 := if h : b < B - 1 then (msg ⟨b, h⟩).2 else ⟨0, hM2⟩
 let m1p (msg : Msg) (b : ℕ) : Fin M1 := if b = 0 then ⟨0, hM1⟩ else m1o msg (b - 1)
 let rS := @rSA Yr CB B n M1 K hM1 hK rE
 let rSP (cbs : Fin (B + 1) → CB) {k : ℕ} (yr_past : Fin k → Yr) : ∀ (b : ℕ), b * n ≤ k → Fin M1 × Fin K := Nat.rec (fun _ => (⟨0, hM1⟩, ⟨0, hK⟩)) fun b ih hbn =>
     let hprev : b * n ≤ k := le_trans (Nat.mul_le_mul_right n (Nat.le_succ b)) hbn
     let st := ih hprev
     if h : b < B + 1 then rE (cbs ⟨b, h⟩) st.1 st.2 (fun t => yr_past ⟨b * n + t.1, by
         have h1 : b.succ * n = b * n + n := Nat.succ_mul b n
         omega⟩)
     else st
 have hsE : ∀ (cbs : Fin (B + 1) → CB) (yr : Fin N → Yr) (k : ℕ) (hk : k ≤ N) (b : ℕ) (hbn : b * n ≤ k), rSP cbs (fun j : Fin k => yr ⟨j.1, lll j.2 hk⟩) b hbn = rS cbs (bPE Yr B n rem yr).1 b := by
   intro cbs yr k hk b
   induction b with
   | zero => intro _; rfl
   | succ b ih =>
     intro hbn
     have hprev : b * n ≤ k := le_trans (Nat.mul_le_mul_right n (Nat.le_succ b)) hbn
     have hL : rSP cbs (fun j : Fin k => yr ⟨j.1, lll j.2 hk⟩) (b + 1) hbn = if h : b < B + 1 then
           let st := rSP cbs (fun j : Fin k => yr ⟨j.1, lll j.2 hk⟩) b hprev
           rE (cbs ⟨b, h⟩) st.1 st.2 (fun t => yr ⟨b * n + t.1, by
             have h1 : (b + 1) * n = b * n + n := Nat.succ_mul b n; omega⟩)
         else rSP cbs (fun j : Fin k => yr ⟨j.1, lll j.2 hk⟩) b hprev := rfl
     have hR : rS cbs (bPE Yr B n rem yr).1 (b + 1) = if h : b < B + 1 then
           let st := rS cbs (bPE Yr B n rem yr).1 b
           rE (cbs ⟨b, h⟩) st.1 st.2 ((bPE Yr B n rem yr).1 ⟨b, h⟩)
         else rS cbs (bPE Yr B n rem yr).1 b := rfl
     rw [hL, hR, ih hprev]
     split <;> rfl
 let eOf (cbs : Fin (B + 1) → CB) (m : Fin M) (i : Fin N) : X := if h : i.1 < (B + 1) * n then
     let b := i.1 / n
     let hb : b < B + 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (B + 1) n])
     let t : Fin n := ⟨i.1 % n, Nat.mod_lt _ hn⟩
     tx (cbs ⟨b, hb⟩) (m1p (eMsg m) b) (m1o (eMsg m) b) (m2o (eMsg m) b) t
   else x0
 let rOf (cbs : Fin (B + 1) → CB) (i : Fin N) (yr_past : Fin i.1 → Yr) : Xr := if h : i.1 < (B + 1) * n then
     let b := i.1 / n
     let hb : b < B + 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (B + 1) n])
     let t : Fin n := ⟨i.1 % n, Nat.mod_lt _ hn⟩
     let hbn : b * n ≤ i.1 := by
       have := Nat.div_mul_le_self i.1 n; exact this
     let st := rSP cbs yr_past b hbn
     rtx (cbs ⟨b, hb⟩) st.1 st.2 t
   else xr0
 let bS (cbs : Fin (B + 1) → CB) (yB : Fin (B + 1) → Fn n Y) : ℕ → Fin M1 × Fin K × Fin M2 := Nat.rec (⟨0, hM1⟩, dec2 (cbs ⟨B, Nat.lt_succ_self B⟩) ⟨0, hM1⟩ (yB ⟨B, Nat.lt_succ_self B⟩), ⟨0, hM2⟩) fun s st => if h : s < B then
         let b : Fin (B + 1) := ⟨B - 1 - s, by omega⟩
         let p := dec1 (cbs b) st.1 st.2.1 (yB b)
         let kprev := dec2 (cbs b) p.1 (yB b)
         (p.1, kprev, p.2)
       else st
 let dOf (cbs : Fin (B + 1) → CB) (y : Fin N → Y) : Fin M :=
   let yB := (bPE Y B n rem y).1
   eMsg.symm fun b : Fin (B - 1) => ((bS cbs yB (B - 1 - b.1)).1, (bS cbs yB (B - b.1)).2.2)
 let gB (cbs : Fin (B + 1) → CB) (msg : Msg) (yrB : Fin (B + 1) → Fn n Yr) (yB : Fin (B + 1) → Fn n Y) (b : Fin (B + 1)) : Prop :=
   let st := rS cbs yrB b.1
   st.1 = m1p msg b.1 →
   (rE (cbs b) (m1p msg b.1) st.2 (yrB b)).1 = m1o msg b.1 ∧ dec1 (cbs b) (m1o msg b.1) (rE (cbs b) (m1p msg b.1) st.2 (yrB b)).2 (yB b) = (m1p msg b.1, m2o msg b.1) ∧ dec2 (cbs b) (m1p msg b.1) (yB b) = st.2
 have hdet : ∀ (cbs : Fin (B + 1) → CB) (m : Fin M) (yr : Fin N → Yr) (y : Fin N → Y), (∀ b : Fin (B + 1), gB cbs (eMsg m) (bPE Yr B n rem yr).1 (bPE Y B n rem y).1 b) → dOf cbs y = m := by
   intro cbs m yr y hg
   set msg := eMsg m
   set yrB := (bPE Yr B n rem yr).1
   set yB := (bPE Y B n rem y).1
   have hf : ∀ b : ℕ, b ≤ B + 1 → (rS cbs yrB b).1 = m1p msg b := by
     intro b
     induction b with
     | zero => intro _; rfl
     | succ b ih =>
       intro hb
       have hb' : b < B + 1 := Nat.lt_of_succ_le hb
       have hprev := ih (Nat.le_of_lt hb')
       dsimp only [rS, rSA]
       simp only [hb', dite_true]
       have hg := (hg ⟨b, hb'⟩ hprev).1
       rw [hprev]
       have hm1p : m1p msg (b + 1) = m1o msg b := by simp [m1p]
       rw [hm1p]; exact hg
   have hb : ∀ s : ℕ, s ≤ B → (bS cbs yB s).1 = m1p msg (B - s) ∧ (bS cbs yB s).2.1 = (rS cbs yrB (B - s)).2 := by
     intro s
     induction s with
     | zero =>
       intro _
       dsimp only [bS]
       have hm1B : m1p msg B = ⟨0, hM1⟩ := by
         have : ¬ (B - 1 < B - 1) := lt_irrefl _
         simp [m1p, m1o, this, (show B ≠ 0 by omega)]
       have hgB := (hg ⟨B, Nat.lt_succ_self B⟩ (hf B (Nat.le_succ B))).2.2
       rw [hm1B] at hgB
       exact ⟨hm1B.symm, hgB⟩
     | succ s ih =>
       intro hs
       have hs' : s < B := Nat.lt_of_succ_le hs
       obtain ⟨hm1_s, hk_s⟩ := ih (Nat.le_of_lt hs')
       dsimp only [bS]
       simp only [hs', dite_true]
       set b : Fin (B + 1) := ⟨B - 1 - s, by omega⟩
       have hb_succ : b.1 + 1 = B - s := by dsimp [b]; omega
       have hm1_eq : m1p msg (B - s) = m1o msg b.1 := by rw [← hb_succ]; simp [m1p]
       have hst_succ : (rS cbs yrB (B - s)).2 = (rE (cbs b) (m1p msg b.1) (rS cbs yrB b.1).2 (yrB b)).2 := by
         rw [← hb_succ]
         have h1 := hf b.1 (Nat.le_of_lt b.2)
         change (if h : b.1 < B + 1 then rE (cbs ⟨b.1, h⟩) (rS cbs yrB b.1).1 (rS cbs yrB b.1).2 (yrB ⟨b.1, h⟩) else rS cbs yrB b.1).2 = _
         simp only [b.2, dite_true, h1]
       have hg := hg b (hf b.1 (Nat.le_of_lt b.2))
       rw [hm1_s, hm1_eq, hk_s, hst_succ, hg.2.1]
       have hb_eq : b.1 = B - (s + 1) := by dsimp [b]; omega
       rw [← hb_eq]
       exact ⟨rfl, hg.2.2⟩
   have hb2 : ∀ b : Fin (B - 1), (bS cbs yB (B - b.1)).2.2 = m2o msg b.1 := by
     intro b
     set s := B - 1 - b.1
     have hs_eq : B - b.1 = s + 1 := by omega
     have hs_lt : s < B := by omega
     rw [hs_eq]
     dsimp only [bS]
     simp only [hs_lt, dite_true]
     obtain ⟨hm1_s, hk_s⟩ := hb s (Nat.le_of_lt hs_lt)
     have hb_eq : (⟨B - 1 - s, by omega⟩ : Fin (B + 1)) = ⟨b.1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
     have hBs : B - s = b.1 + 1 := by dsimp [s]; omega
     have hm1_eq : m1p msg (B - s) = m1o msg b.1 := by rw [hBs]; simp [m1p]
     have hst_succ : (rS cbs yrB (B - s)).2 = (rE (cbs ⟨b.1, by omega⟩) (m1p msg b.1) (rS cbs yrB b.1).2 (yrB ⟨b.1, by omega⟩)).2 := by
       rw [hBs]
       have h1 := hf b.1 (by omega)
       change (if h : b.1 < B + 1 then rE (cbs ⟨b.1, h⟩) (rS cbs yrB b.1).1 (rS cbs yrB b.1).2 (yrB ⟨b.1, h⟩) else rS cbs yrB b.1).2 = _
       simp only [show b.1 < B + 1 by omega, dite_true, h1]
     have hg := (hg ⟨b.1, by omega⟩ (hf b.1 (by omega))).2.1
     rw [hb_eq, hm1_s, hm1_eq, hk_s, hst_succ, hg]
   dsimp only [dOf]
   rw [Equiv.symm_apply_eq]
   ext b
   · have h1 := (hb (B - 1 - b.1) (by omega)).1
     have hBs : B - (B - 1 - b.1) = b.1 + 1 := by omega
     rw [h1, hBs]; simp [m1p, m1o, b.2, msg]
   · have h2 := hb2 b
     rw [h2]; simp [m2o, b.2, msg]
 let multiProb (cbs : Fin (B + 1) → CB) : ℝ := ∏ b : Fin (B + 1), cP (cbs b)
 have hmultiProb : iP multiProb := by
   refine ⟨fun cbs => prod_nonneg fun b _ => hcP.1 _, ?_⟩
   unfold multiProb
   rw [← Fintype.prod_sum]
   simp [hcP.2]
 have hchan_fac : ∀ (cbs : Fin (B + 1) → CB) (m : Fin M) (yr : Fin N → Yr) (y : Fin N → Y), (∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i)) = (∏ b : Fin (B + 1), ∏ t : Fin n, W (tx (cbs b) (m1p (eMsg m) b.1) (m1o (eMsg m) b.1) (m2o (eMsg m) b.1) t, rtx (cbs b) (rS cbs (bPE Yr B n rem yr).1 b.1).1 (rS cbs (bPE Yr B n rem yr).1 b.1).2 t) ((bPE Y B n rem y).1 b t, (bPE Yr B n rem yr).1 b t)) * (∏ r : Fin rem, W (x0, xr0) ((bPE Y B n rem y).2 r, (bPE Yr B n rem yr).2 r)) := by
   intro cbs m yr y
   rw [prod_blockPad]
   congr 1
   · refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun t _ => ?_
     have hlt : b.1 * n + t.1 < (B + 1) * n := block_idx_lt b t
     have hdiv : (b.1 * n + t.1) / n = b.1 := by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt t.2, add_zero]
     have hmod : (b.1 * n + t.1) % n = t.1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
     dsimp only [eOf, rOf]
     simp only [hlt, dite_true]
     have hbe : (⟨(b.1 * n + t.1) / n, Nat.div_lt_of_lt_mul (by linarith [mul_comm (B + 1) n])⟩ : Fin (B + 1)) = b := Fin.ext hdiv
     have hte : (⟨(b.1 * n + t.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = t := Fin.ext hmod
     have hst : rSP cbs (fun j : Fin (b.1 * n + t.1) => yr ⟨j.1, Nat.lt_trans j.2 (Nat.lt_of_lt_of_le (block_idx_lt b t) (Nat.le_add_right _ _))⟩) ((b.1 * n + t.1) / n) (Nat.div_mul_le_self _ _) = rS cbs (bPE Yr B n rem yr).1 b.1 := by
       rw [hsE cbs yr (b.1 * n + t.1) (le_of_lt (Nat.lt_of_lt_of_le (block_idx_lt b t) (Nat.le_add_right _ _))) ((b.1 * n + t.1) / n) (Nat.div_mul_le_self _ _), hdiv]
     rw [hst]
     simp only [hbe, hte, hdiv]; rfl
   · refine Finset.prod_congr rfl fun r _ => ?_
     have hge : ¬ ((B + 1) * n + r.1 < (B + 1) * n) := by omega
     dsimp only [eOf, rOf]; simp only [hge, dite_false]; rfl
 have hexp_m : ∀ m : Fin M, ∑ cbs : Fin (B + 1) → CB, multiProb cbs * ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ ((B + 1 : ℕ) : ℝ) * η := by
   intro m
   set msg := eMsg m
   have hstep1 : ∀ cbs : Fin (B + 1) → CB, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ ∑ b : Fin (B + 1), ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := by
     intro cbs
     let eYr := bPE Yr B n rem
     let eY := bPE Y B n rem
     rw [← Equiv.sum_comp eYr.symm]
     have hswapY : ∀ yr' : (Fin (B + 1) → Fn n Yr) × (Fin rem → Yr), ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => eYr.symm yr' ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, eYr.symm yr' i) else 0) = ∑ y' : (Fin (B + 1) → Fn n Y) × (Fin rem → Y), (if dOf cbs (eY.symm y') ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => eYr.symm yr' ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (eY.symm y' i, eYr.symm yr' i) else 0) := fun _ => (Equiv.sum_comp eY.symm _).symm
     simp_rw [hswapY, spt]
     have hpad_sum : ∑ yrP : Fin rem → Yr, ∑ yP : Fin rem → Y, ∏ r : Fin rem, W (x0, xr0) (yP r, yrP r) = 1 := by
       have h1 : ∀ yrP : Fin rem → Yr, ∑ yP : Fin rem → Y, ∏ r : Fin rem, W (x0, xr0) (yP r, yrP r) = ∏ r : Fin rem, ∑ y0 : Y, W (x0, xr0) (y0, yrP r) := fun yrP => (Fintype.prod_sum (fun r y0 => W (x0, xr0) (y0, yrP r))).symm
       simp_rw [h1]
       rw [← Fintype.prod_sum (fun (_ : Fin rem) yr0 => ∑ y0 : Y, W (x0, xr0) (y0, yr0))]
       refine p1 fun r _ => ?_
       rw [scc]
       simpa [spt] using hW.2 (x0, xr0)
     have hle_blocks : ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yrP : Fin rem → Yr, ∑ yB : Fin (B + 1) → Fn n Y, ∑ yP : Fin rem → Y, (if dOf cbs (eY.symm (yB, yP)) ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => eYr.symm (yrB, yrP) ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (eY.symm (yB, yP) i, eYr.symm (yrB, yrP) i) else 0) ≤ ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, (if ∀ b : Fin (B + 1), gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := by
       refine sl fun yrB _ => ?_
       rw [scc]
       refine sl fun yB _ => ?_
       calc ∑ yrP : Fin rem → Yr, ∑ yP : Fin rem → Y, (if dOf cbs (eY.symm (yB, yP)) ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => eYr.symm (yrB, yrP) ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (eY.symm (yB, yP) i, eYr.symm (yrB, yrP) i) else 0) ≤ ∑ yrP : Fin rem → Yr, ∑ yP : Fin rem → Y, (if ∀ b : Fin (B + 1), gB cbs msg yrB yB b then 0 else (∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) * ∏ r : Fin rem, W (x0, xr0) (yP r, yrP r)) := by
             refine sl fun yrP _ => sl fun yP _ => ?_
             rw [hchan_fac cbs m (eYr.symm (yrB, yrP)) (eY.symm (yB, yP))]
             dsimp only [eYr, eY]
             simp only [Equiv.apply_symm_apply]
             by_cases hall : ∀ b : Fin (B + 1), gB cbs msg yrB yB b
             · have hdec : dOf cbs ((bPE Y B n rem).symm (yB, yP)) = m := by
                 refine hdet cbs m ((bPE Yr B n rem).symm (yrB, yrP)) ((bPE Y B n rem).symm (yB, yP)) ?_
                 simpa [Equiv.apply_symm_apply] using hall
               rw [if_pos hall, if_neg (not_not.mpr hdec)]
             · rw [if_neg hall]
               by_cases hd : dOf cbs ((bPE Y B n rem).symm (yB, yP)) ≠ m
               · rw [if_pos hd]
               · rw [if_neg hd]
                 exact mn (pn fun _ => pn fun _ => hW.1 _ _) (pn fun _ => hW.1 _ _)
         _ = (if ∀ b : Fin (B + 1), gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := by
             by_cases hall : ∀ b : Fin (B + 1), gB cbs msg yrB yB b
             · simp [hall]
             · simp only [hall, ite_false]
               simp_rw [← ms]
               rw [hpad_sum, mul_one]
     have hswap_rhs : (∑ b : Fin (B + 1), ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t))) = ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, ∑ b : Fin (B + 1), (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := by
       rw [scc]
       exact sc fun _ _ => scc
     rw [hswap_rhs]
     refine hle_blocks.trans ?_
     refine sl fun yrB _ => sl fun yB _ => ?_
     by_cases hall : ∀ b : Fin (B + 1), gB cbs msg yrB yB b
     · simp [hall]
     · simp only [hall, ite_false]
       push Not at hall; obtain ⟨b0, hb0⟩ := hall
       calc (∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) = (if gB cbs msg yrB yB b0 then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := by simp [hb0]
         _ ≤ ∑ b : Fin (B + 1), (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := single_le_sum (f := fun b : Fin (B + 1) => if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) (fun b _ => by
                 split; exact le_rfl
                 exact pn fun _ => pn fun _ => hW.1 _ _)
               (mem_univ b0)
   have hstep2 : ∀ b : Fin (B + 1), ∑ cbs : Fin (B + 1) → CB, multiProb cbs * ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) ≤ η := by
     intro b
     suffices hgen : ∀ (k : ℕ) (b : Fin k) (hk : k ≤ B + 1), ∑ cbs : Fin k → CB, (∏ j : Fin k, cP (cbs j)) * ∑ yrB : Fin k → Fn n Yr, ∑ yB : Fin k → Fn n Y, (let eC (j : Fin (B + 1)) : CB := if h : j.1 < k then cbs ⟨j.1, h⟩ else cb0
              let eYr (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yrB ⟨j.1, h⟩ else fun _ => yr0
              let eY (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k then yB ⟨j.1, h⟩ else fun _ => y0
              if gB eC msg eYr eY ⟨b.1, lll b.2 hk⟩ then 0
              else ∏ j : Fin k, ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS eC eYr j.1).1 (rS eC eYr j.1).2 t) (yB j t, yrB j t)) ≤ η by
       have hspec := hgen (B + 1) b le_rfl
       convert hspec using 1
       refine sc fun cbs _ => ?_
       congr 1
       refine sc fun yrB _ => sc fun yB _ => ?_
       have he1 : (fun j : Fin (B + 1) => if h : j.1 < B + 1 then cbs ⟨j.1, h⟩ else cb0) = cbs := by ext j; simp [j.2]
       have he2 : (fun j : Fin (B + 1) => if h : j.1 < B + 1 then yrB ⟨j.1, h⟩ else fun _ => yr0) = yrB := by ext j t; simp [j.2]
       have he3 : (fun j : Fin (B + 1) => if h : j.1 < B + 1 then yB ⟨j.1, h⟩ else fun _ => y0) = yB := by ext j t; simp [j.2]
       simp only [he1, he2, he3]
     have hstate_cong := @relayStateAux_cong Yr CB B n M1 K hM1 hK rE
     have hsum_k_one : ∀ (k : ℕ) (hk : k ≤ B + 1), ∑ cbs : Fin k → CB, (∏ j : Fin k, cP (cbs j)) * ∑ yrB : Fin k → Fn n Yr, ∑ yB : Fin k → Fn n Y, ∏ j : Fin k, ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS (fun r => if h : r.1 < k then cbs ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yrB ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k then cbs ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yrB ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (yB j t, yrB j t) = 1 := by
       intro k
       induction k with
       | zero => intro _; simp
       | succ k ih =>
         intro hk
         let eCB := fse CB k
         let eYr := fse (Fn n Yr) k
         let eY := fse (Fn n Y) k
         rw [← Equiv.sum_comp eCB.symm, spt]
         have hinner : ∀ (cp : Fin k → CB) (cl : CB), ∑ yrB : Fin (k + 1) → Fn n Yr, ∑ yB : Fin (k + 1) → Fn n Y, ∏ j : Fin (k + 1), ∏ t : Fin n, W (tx (eCB.symm (cp, cl) j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (eCB.symm (cp, cl) j) (rS (fun r => if h : r.1 < k + 1 then eCB.symm (cp, cl) ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k + 1 then yrB ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k + 1 then eCB.symm (cp, cl) ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k + 1 then yrB ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (yB j t, yrB j t) = ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, ∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (zp j t, yp j t) := by
           intro cp cl
           rw [← Equiv.sum_comp eYr.symm]
           simp_rw [← Equiv.sum_comp eY.symm, spt]
           have hlast_one : ∀ (x : Fn n X) (xr : Fn n Xr), ∑ yrL : Fn n Yr, ∑ yL : Fn n Y, ∏ t : Fin n, W (x t, xr t) (yL t, yrL t) = 1 := by
             intro x xr
             have h1 : ∀ yrL : Fn n Yr, ∑ yL : Fn n Y, ∏ t : Fin n, W (x t, xr t) (yL t, yrL t) = ∏ t : Fin n, ∑ y0 : Y, W (x t, xr t) (y0, yrL t) := fun yrL => (Fintype.prod_sum (fun t y0 => W (x t, xr t) (y0, yrL t))).symm
             simp_rw [h1]; rw [← Fintype.prod_sum (fun t yr0 => ∑ y0 : Y, W (x t, xr t) (y0, yr0))]
             refine p1 fun t _ => ?_
             rw [scc]; simpa [spt] using hW.2 (x t, xr t)
           refine sc fun yp _ => ?_
           rw [scc]
           refine sc fun zp _ => ?_
           have hfac_last : ∀ (yl : Fn n Yr) (zl : Fn n Y), (∏ j : Fin (k + 1), ∏ t : Fin n, W (tx (eCB.symm (cp, cl) j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (eCB.symm (cp, cl) j) (rS (fun r => if h : r.1 < k + 1 then eCB.symm (cp, cl) ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k + 1 then eYr.symm (yp, yl) ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k + 1 then eCB.symm (cp, cl) ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k + 1 then eYr.symm (yp, yl) ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (eY.symm (zp, zl) j t, eYr.symm (yp, yl) j t)) = (∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (zp j t, yp j t)) * (∏ t : Fin n, W (tx cl (m1p msg k) (m1o msg k) (m2o msg k) t, rtx cl (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) k).1 (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) k).2 t) (zl t, yl t)) := by
             intro yl zl
             rw [Fin.prod_univ_castSucc]
             congr 1
             · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ => ?_
               have hc : eCB.symm (cp, cl) j.castSucc = cp j := fsc cp cl j
               have hyr : eYr.symm (yp, yl) j.castSucc = yp j := fsc yp yl j
               have hy : eY.symm (zp, zl) j.castSucc = zp j := fsc zp zl j
               have hst : rS (fun r => if h : r.1 < k + 1 then eCB.symm (cp, cl) ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k + 1 then eYr.symm (yp, yl) ⟨r.1, h⟩ else fun _ => yr0) j.1 = rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1 := by
                 apply hstate_cong; intro r hr
                 have hrk : r.1 < k := lt_trans hr j.2
                 have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hrk
                 simp only [hrk, hrk1, dite_true]
                 exact ⟨fsc cp cl ⟨r.1, hrk⟩, fsc yp yl ⟨r.1, hrk⟩⟩
               simp only [hc, hyr, hy, Fin.val_castSucc, Fin.val_last, hst]
             · refine Finset.prod_congr rfl fun t _ => ?_
               have hc : eCB.symm (cp, cl) (Fin.last k) = cl := fsl cp cl
               have hyr : eYr.symm (yp, yl) (Fin.last k) = yl := fsl yp yl
               have hy : eY.symm (zp, zl) (Fin.last k) = zl := fsl zp zl
               have hst : rS (fun r => if h : r.1 < k + 1 then eCB.symm (cp, cl) ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k + 1 then eYr.symm (yp, yl) ⟨r.1, h⟩ else fun _ => yr0) k = rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) k := by
                 apply hstate_cong; intro r hr
                 have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hr
                 simp only [hr, hrk1, dite_true]
                 exact ⟨fsc cp cl ⟨r.1, hr⟩, fsc yp yl ⟨r.1, hr⟩⟩
               simp only [hc, hyr, hy, Fin.val_castSucc, Fin.val_last, hst]
           simp_rw [hfac_last, ← ms]
           rw [hlast_one, mul_one]
         simp_rw [hinner]
         have hprob_split : ∀ (cp : Fin k → CB) (cl : CB), (∏ j : Fin (k + 1), cP (eCB.symm (cp, cl) j)) = (∏ j : Fin k, cP (cp j)) * cP cl := by
           intro cp cl
           rw [Fin.prod_univ_castSucc]
           congr 1
           · refine Finset.prod_congr rfl fun j _ => ?_
             exact congrArg cP (fsc cp cl j)
           · exact congrArg cP (fsl cp cl)
         simp_rw [hprob_split, mul_assoc]
         calc ∑ cp : Fin k → CB, ∑ cl : CB, (∏ j : Fin k, cP (cp j)) * (cP cl * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, ∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (zp j t, yp j t)) = ∑ cp : Fin k → CB, (∏ j : Fin k, cP (cp j)) * ((∑ cl : CB, cP cl) * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, ∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun r => if h : r.1 < k then cp ⟨r.1, h⟩ else cb0) (fun r => if h : r.1 < k then yp ⟨r.1, h⟩ else fun _ => yr0) j.1).2 t) (zp j t, yp j t)) := by
               refine sc fun cp _ => ?_
               rw [← ms, ← sm]
           _ = 1 := by simp_rw [hcP.2, one_mul]; exact ih (Nat.le_of_succ_le hk)
     intro k
     induction k with
     | zero => intro b; exact Fin.elim0 b
     | succ k ih =>
       intro b hk
       let eCB := fse CB k
       let eYr := fse (Fn n Yr) k
       let eY := fse (Fn n Y) k
       by_cases hbk : b.1 < k
       · -- Case 1: `b < k`. Last block `k` is independent of `gB ... b` and sums to 1!
         rw [← Equiv.sum_comp eCB.symm, spt]
         have hrd : ∀ (cp : Fin k → CB) (cl : CB), ∑ yrB : Fin (k + 1) → Fn n Yr, ∑ yB : Fin (k + 1) → Fn n Y, (let eC (j : Fin (B + 1)) : CB := if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0
                let eYr (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k + 1 then yrB ⟨j.1, h⟩ else fun _ => yr0
                let eY (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k + 1 then yB ⟨j.1, h⟩ else fun _ => y0
                if gB eC msg eYr eY ⟨b.1, lll b.2 hk⟩ then 0
                else ∏ j : Fin (k + 1), ∏ t : Fin n, W (tx (eCB.symm (cp, cl) j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (eCB.symm (cp, cl) j) (rS eC eYr j.1).1 (rS eC eYr j.1).2 t) (yB j t, yrB j t)) =
             ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                let eYr (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                let eY (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k then zp ⟨j.1, h⟩ else fun _ => y0
                if gB eC msg eYr eY ⟨b.1, lll hbk (Nat.le_of_succ_le hk)⟩ then 0
                else ∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC eYr j.1).1 (rS eC eYr j.1).2 t) (zp j t, yp j t)) := by
           intro cp cl
           rw [← Equiv.sum_comp eYr.symm]
           simp_rw [← Equiv.sum_comp eY.symm, spt]
           have hlast_one : ∀ (x : Fn n X) (xr : Fn n Xr), ∑ yrL : Fn n Yr, ∑ yL : Fn n Y, ∏ t : Fin n, W (x t, xr t) (yL t, yrL t) = 1 := by
             intro x xr
             have h1 : ∀ yrL : Fn n Yr, ∑ yL : Fn n Y, ∏ t : Fin n, W (x t, xr t) (yL t, yrL t) = ∏ t : Fin n, ∑ y0 : Y, W (x t, xr t) (y0, yrL t) := fun yrL => (Fintype.prod_sum (fun t y0 => W (x t, xr t) (y0, yrL t))).symm
             simp_rw [h1]; rw [← Fintype.prod_sum (fun t yr0 => ∑ y0 : Y, W (x t, xr t) (y0, yr0))]
             refine p1 fun t _ => ?_
             rw [scc]; simpa [spt] using hW.2 (x t, xr t)
           refine sc fun yp _ => ?_
           rw [scc]
           refine sc fun zp _ => ?_
           let eC0 (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
           let extYr0 (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
           let extY0 (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k then zp ⟨j.1, h⟩ else fun _ => y0
           have hgb_eq : ∀ yl zl, gB (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) msg (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) (fun j => if h : j.1 < k + 1 then eY.symm (zp, zl) ⟨j.1, h⟩ else fun _ => y0) ⟨b.1, lll b.2 hk⟩ ↔ gB eC0 msg extYr0 extY0 ⟨b.1, lll hbk (Nat.le_of_succ_le hk)⟩ := by
             intro yl zl
             dsimp only [gB, eC0, extYr0, extY0]
             have hst : rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) b.1 = rS (fun j => if h : j.1 < k then cp ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0) b.1 := by
               apply hstate_cong; intro r hr
               have hrk : r.1 < k := lt_trans hr hbk
               have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hrk
               simp only [hrk, hrk1, dite_true]
               exact ⟨fsc cp cl ⟨r.1, hrk⟩, fsc yp yl ⟨r.1, hrk⟩⟩
             have hbk1 : b.1 < k + 1 := b.2
             simp only [hbk, hbk1, dite_true, hst]
             have hc : eCB.symm (cp, cl) b = cp ⟨b.1, hbk⟩ := fsc cp cl ⟨b.1, hbk⟩
             have hyr : eYr.symm (yp, yl) b = yp ⟨b.1, hbk⟩ := fsc yp yl ⟨b.1, hbk⟩
             have hy : eY.symm (zp, zl) b = zp ⟨b.1, hbk⟩ := fsc zp zl ⟨b.1, hbk⟩
             rw [hc, hyr, hy]
           by_cases hg : gB eC0 msg extYr0 extY0 ⟨b.1, lll hbk (Nat.le_of_succ_le hk)⟩
           · rw [if_pos hg]
             refine sz0 fun yl => sz0 fun zl => ?_
             rw [if_pos ((hgb_eq yl zl).mpr hg)]
           · rw [if_neg hg]
             have htm : ∀ yl zl, (if gB (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) msg (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) (fun j => if h : j.1 < k + 1 then eY.symm (zp, zl) ⟨j.1, h⟩ else fun _ => y0) ⟨b.1, lll b.2 hk⟩ then 0 else ∏ j : Fin (k + 1), ∏ t : Fin n, W (tx (eCB.symm (cp, cl) j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (eCB.symm (cp, cl) j) (rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) j.1).1 (rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) j.1).2 t) (eY.symm (zp, zl) j t, eYr.symm (yp, yl) j t)) = (∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC0 extYr0 j.1).1 (rS eC0 extYr0 j.1).2 t) (zp j t, yp j t)) * (∏ t : Fin n, W (tx cl (m1p msg k) (m1o msg k) (m2o msg k) t, rtx cl (rS eC0 extYr0 k).1 (rS eC0 extYr0 k).2 t) (zl t, yl t)) := by
               intro yl zl
               rw [if_neg (mt (hgb_eq yl zl).mp hg), Fin.prod_univ_castSucc]
               congr 1
               · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ => ?_
                 have hc : eCB.symm (cp, cl) j.castSucc = cp j := fsc cp cl j
                 have hyr : eYr.symm (yp, yl) j.castSucc = yp j := fsc yp yl j
                 have hy : eY.symm (zp, zl) j.castSucc = zp j := fsc zp zl j
                 have hst : rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) j.1 = rS eC0 extYr0 j.1 := by
                   apply hstate_cong; intro r hr
                   have hrk : r.1 < k := lt_trans hr j.2
                   have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hrk
                   simp only [eC0, extYr0, hrk, hrk1, dite_true]
                   exact ⟨fsc cp cl ⟨r.1, hrk⟩, fsc yp yl ⟨r.1, hrk⟩⟩
                 simp only [hc, hyr, hy, Fin.val_castSucc, Fin.val_last, hst]
               · refine Finset.prod_congr rfl fun t _ => ?_
                 have hc : eCB.symm (cp, cl) (Fin.last k) = cl := fsl cp cl
                 have hyr : eYr.symm (yp, yl) (Fin.last k) = yl := fsl yp yl
                 have hy : eY.symm (zp, zl) (Fin.last k) = zl := fsl zp zl
                 have hst : rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) k = rS eC0 extYr0 k := by
                   apply hstate_cong; intro r hr
                   have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hr
                   simp only [eC0, extYr0, hr, hrk1, dite_true]
                   exact ⟨fsc cp cl ⟨r.1, hr⟩, fsc yp yl ⟨r.1, hr⟩⟩
                 simp only [hc, hyr, hy, Fin.val_castSucc, Fin.val_last, hst]
             simp_rw [htm, ← ms]
             rw [hlast_one, mul_one]
         simp_rw [hrd]
         have hprob_split : ∀ (cp : Fin k → CB) (cl : CB), (∏ j : Fin (k + 1), cP (eCB.symm (cp, cl) j)) = (∏ j : Fin k, cP (cp j)) * cP cl := by
           intro cp cl; rw [Fin.prod_univ_castSucc]; congr 1
           · refine Finset.prod_congr rfl fun j _ => ?_; exact congrArg cP (fsc cp cl j)
           · exact congrArg cP (fsl cp cl)
         simp_rw [hprob_split, mul_assoc]
         have hpl : ∑ cp : Fin k → CB, ∑ cl : CB, (∏ j : Fin k, cP (cp j)) * (cP cl * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                  let eYr (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                  let eY (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k then zp ⟨j.1, h⟩ else fun _ => y0
                  if gB eC msg eYr eY ⟨b.1, lll hbk (Nat.le_of_succ_le hk)⟩ then 0
                  else ∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC eYr j.1).1 (rS eC eYr j.1).2 t) (zp j t, yp j t))) =
             ∑ cp : Fin k → CB, (∏ j : Fin k, cP (cp j)) * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                  let eYr (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                  let eY (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k then zp ⟨j.1, h⟩ else fun _ => y0
                  if gB eC msg eYr eY ⟨b.1, lll hbk (Nat.le_of_succ_le hk)⟩ then 0
                  else ∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC eYr j.1).1 (rS eC eYr j.1).2 t) (zp j t, yp j t)) := by
           refine sc fun cp _ => ?_
           rw [← ms, ← sm, hcP.2, one_mul]
         rw [hpl]
         exact ih ⟨b.1, hbk⟩ (Nat.le_of_succ_le hk)
       · -- Case 2: `b = Fin.last k`! Condition on `(cp, yp, zp)`, apply `hbl` to `(cl, yl, zl)`,
         have hb_eq : b.1 = k := by omega
         have hb_last : b = Fin.last k := Fin.ext hb_eq
         rw [← Equiv.sum_comp eCB.symm, spt]
         have hprob_split : ∀ (cp : Fin k → CB) (cl : CB), (∏ j : Fin (k + 1), cP (eCB.symm (cp, cl) j)) = (∏ j : Fin k, cP (cp j)) * cP cl := by
           intro cp cl; rw [Fin.prod_univ_castSucc]; congr 1
           · refine Finset.prod_congr rfl fun j _ => ?_; exact congrArg cP (fsc cp cl j)
           · exact congrArg cP (fsl cp cl)
         have hsi : ∀ (cp : Fin k → CB) (cl : CB), ∑ yrB : Fin (k + 1) → Fn n Yr, ∑ yB : Fin (k + 1) → Fn n Y, (let eC (j : Fin (B + 1)) : CB := if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0
                let eYr (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k + 1 then yrB ⟨j.1, h⟩ else fun _ => yr0
                let eY (j : Fin (B + 1)) : Fn n Y := if h : j.1 < k + 1 then yB ⟨j.1, h⟩ else fun _ => y0
                if gB eC msg eYr eY ⟨b.1, lll b.2 hk⟩ then 0
                else ∏ j : Fin (k + 1), ∏ t : Fin n, W (tx (eCB.symm (cp, cl) j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (eCB.symm (cp, cl) j) (rS eC eYr j.1).1 (rS eC eYr j.1).2 t) (yB j t, yrB j t)) =
             ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC0 (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                let extYr0 (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                let st := rS eC0 extYr0 k
                (∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC0 extYr0 j.1).1 (rS eC0 extYr0 j.1).2 t) (zp j t, yp j t)) * (if st.1 = m1p msg k then ∑ yl : Fn n Yr, ∑ zl : Fn n Y, (if (rE cl (m1p msg k) st.2 yl).1 = m1o msg k ∧ dec1 cl (m1o msg k) (rE cl (m1p msg k) st.2 yl).2 zl = (m1p msg k, m2o msg k) ∧ dec2 cl (m1p msg k) zl = st.2 then 0 else ∏ t : Fin n, W (tx cl (m1p msg k) (m1o msg k) (m2o msg k) t, rtx cl (m1p msg k) st.2 t) (zl t, yl t)) else 0)) := by
           intro cp cl
           rw [← Equiv.sum_comp eYr.symm]
           simp_rw [← Equiv.sum_comp eY.symm, spt]
           refine sc fun yp _ => ?_
           rw [scc]
           refine sc fun zp _ => ?_
           let eC0 (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
           let extYr0 (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
           have hst_k : ∀ yl, rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) k = rS eC0 extYr0 k := by
             intro yl
             apply hstate_cong; intro r hr
             have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hr
             simp only [eC0, extYr0, hr, hrk1, dite_true]
             exact ⟨fsc cp cl ⟨r.1, hr⟩, fsc yp yl ⟨r.1, hr⟩⟩
           by_cases hst1 : (rS eC0 extYr0 k).1 = m1p msg k
           · rw [if_pos hst1]; simp_rw [ms]
             refine sc fun yl _ => sc fun zl _ => ?_
             have hgb_iff : gB (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) msg (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) (fun j => if h : j.1 < k + 1 then eY.symm (zp, zl) ⟨j.1, h⟩ else fun _ => y0) ⟨b.1, lll b.2 hk⟩ ↔ ((rE cl (m1p msg k) (rS eC0 extYr0 k).2 yl).1 = m1o msg k ∧ dec1 cl (m1o msg k) (rE cl (m1p msg k) (rS eC0 extYr0 k).2 yl).2 zl = (m1p msg k, m2o msg k) ∧ dec2 cl (m1p msg k) zl = (rS eC0 extYr0 k).2) := by
               dsimp only [gB]
               simp only [hb_eq, Nat.lt_succ_self k, dite_true, hst_k yl, hst1, true_implies]
               have hc : eCB.symm (cp, cl) ⟨k, Nat.lt_succ_self k⟩ = cl := fsl cp cl
               have hyr : eYr.symm (yp, yl) ⟨k, Nat.lt_succ_self k⟩ = yl := fsl yp yl
               have hy : eY.symm (zp, zl) ⟨k, Nat.lt_succ_self k⟩ = zl := fsl zp zl
               rw [hc, hyr, hy]
             by_cases hg : (rE cl (m1p msg k) (rS eC0 extYr0 k).2 yl).1 = m1o msg k ∧ dec1 cl (m1o msg k) (rE cl (m1p msg k) (rS eC0 extYr0 k).2 yl).2 zl = (m1p msg k, m2o msg k) ∧ dec2 cl (m1p msg k) zl = (rS eC0 extYr0 k).2
             · rw [if_pos (hgb_iff.mpr hg), if_pos hg, mul_zero]
             · rw [if_neg (mt hgb_iff.mp hg), if_neg hg, Fin.prod_univ_castSucc]
               congr 1
               · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ => ?_
                 have hc : eCB.symm (cp, cl) j.castSucc = cp j := fsc cp cl j
                 have hyr : eYr.symm (yp, yl) j.castSucc = yp j := fsc yp yl j
                 have hy : eY.symm (zp, zl) j.castSucc = zp j := fsc zp zl j
                 have hstj : rS (fun j => if h : j.1 < k + 1 then eCB.symm (cp, cl) ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k + 1 then eYr.symm (yp, yl) ⟨j.1, h⟩ else fun _ => yr0) j.1 = rS eC0 extYr0 j.1 := by
                   apply hstate_cong; intro r hr
                   have hrk : r.1 < k := lt_trans hr j.2
                   have hrk1 : r.1 < k + 1 := Nat.lt_succ_of_lt hrk
                   simp only [eC0, extYr0, hrk, hrk1, dite_true]
                   exact ⟨fsc cp cl ⟨r.1, hrk⟩, fsc yp yl ⟨r.1, hrk⟩⟩
                 simp only [hc, hyr, hy, Fin.val_castSucc, hstj]; rfl
               · refine Finset.prod_congr rfl fun t _ => ?_
                 have hc : eCB.symm (cp, cl) (Fin.last k) = cl := fsl cp cl
                 have hyr : eYr.symm (yp, yl) (Fin.last k) = yl := fsl yp yl
                 have hy : eY.symm (zp, zl) (Fin.last k) = zl := fsl zp zl
                 rw [hc, hyr, hy, Fin.val_last, hst_k yl, hst1]
           · rw [if_neg hst1, mul_zero]
             refine sz0 fun yl => sz0 fun zl => ?_
             rw [if_pos]
             dsimp only [gB]
             simp only [hb_eq, hst_k yl]
             intro h; exact (hst1 h).elim
         simp_rw [hprob_split, hsi, mul_assoc]
         calc ∑ cp : Fin k → CB, ∑ cl : CB, (∏ j : Fin k, cP (cp j)) * (cP cl * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC0 (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                    let extYr0 (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                    let st := rS eC0 extYr0 k
                    (∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC0 extYr0 j.1).1 (rS eC0 extYr0 j.1).2 t) (zp j t, yp j t)) * (if st.1 = m1p msg k then ∑ yl : Fn n Yr, ∑ zl : Fn n Y, (if (rE cl (m1p msg k) st.2 yl).1 = m1o msg k ∧ dec1 cl (m1o msg k) (rE cl (m1p msg k) st.2 yl).2 zl = (m1p msg k, m2o msg k) ∧ dec2 cl (m1p msg k) zl = st.2 then 0 else ∏ t : Fin n, W (tx cl (m1p msg k) (m1o msg k) (m2o msg k) t, rtx cl (m1p msg k) st.2 t) (zl t, yl t)) else 0)))
             = ∑ cp : Fin k → CB, (∏ j : Fin k, cP (cp j)) * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC0 (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                    let extYr0 (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                    let st := rS eC0 extYr0 k
                    (∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC0 extYr0 j.1).1 (rS eC0 extYr0 j.1).2 t) (zp j t, yp j t)) * (if st.1 = m1p msg k then ∑ cl : CB, cP cl * ∑ yl : Fn n Yr, ∑ zl : Fn n Y, (if (rE cl (m1p msg k) st.2 yl).1 = m1o msg k ∧ dec1 cl (m1o msg k) (rE cl (m1p msg k) st.2 yl).2 zl = (m1p msg k, m2o msg k) ∧ dec2 cl (m1p msg k) zl = st.2 then 0 else ∏ t : Fin n, W (tx cl (m1p msg k) (m1o msg k) (m2o msg k) t, rtx cl (m1p msg k) st.2 t) (zl t, yl t)) else 0)) := by
               refine sc fun cp _ => ?_
               rw [← ms]; congr 1
               simp_rw [ms]
               rw [scc]
               refine sc fun yp _ => ?_
               rw [scc]
               refine sc fun zp _ => ?_
               by_cases hst1 : (rS (fun j => if h : j.1 < k then cp ⟨j.1, h⟩ else cb0) (fun j => if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0) k).1 = m1p msg k
               · simp only [hst1, ite_true, ms]
                 refine sc fun cl _ => by ring
               · simp [hst1]
           _ ≤ ∑ cp : Fin k → CB, (∏ j : Fin k, cP (cp j)) * ∑ yp : Fin k → Fn n Yr, ∑ zp : Fin k → Fn n Y, (let eC0 (j : Fin (B + 1)) : CB := if h : j.1 < k then cp ⟨j.1, h⟩ else cb0
                    let extYr0 (j : Fin (B + 1)) : Fn n Yr := if h : j.1 < k then yp ⟨j.1, h⟩ else fun _ => yr0
                    (∏ j : Fin k, ∏ t : Fin n, W (tx (cp j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cp j) (rS eC0 extYr0 j.1).1 (rS eC0 extYr0 j.1).2 t) (zp j t, yp j t)) * η) := by
               have hη_nn : 0 ≤ η := by
                 have h0 := hbl ⟨0, hM1⟩ ⟨0, hK⟩ ⟨0, hM1⟩ ⟨0, hM2⟩
                 refine le_trans ?_ h0
                 exact sum_nonneg fun cb _ => mn (hcP.1 cb) (sum_nonneg fun yr _ => sum_nonneg fun y _ => by
                     split; exact le_rfl; exact pn fun _ => hW.1 _ _)
               refine sl fun cp _ => ml (sl fun yp _ => sl fun zp _ => ml ?_ (pn fun _ => pn fun _ => hW.1 _ _)) (pn fun _ => hcP.1 _)
               split
               · exact hbl (m1p msg k) _ (m1o msg k) (m2o msg k)
               · exact hη_nn
           _ = η := by
               simp_rw [← sm, ← mul_assoc, ← sm]
               rw [hsum_k_one k (Nat.le_of_succ_le hk), one_mul]
   calc ∑ cbs : Fin (B + 1) → CB, multiProb cbs * ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ ∑ cbs : Fin (B + 1) → CB, multiProb cbs * ∑ b : Fin (B + 1), ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := sl fun cbs _ => ml (hstep1 cbs) (hmultiProb.1 cbs)
     _ = ∑ b : Fin (B + 1), ∑ cbs : Fin (B + 1) → CB, multiProb cbs * ∑ yrB : Fin (B + 1) → Fn n Yr, ∑ yB : Fin (B + 1) → Fn n Y, (if gB cbs msg yrB yB b then 0 else ∏ j : Fin (B + 1), ∏ t : Fin n, W (tx (cbs j) (m1p msg j.1) (m1o msg j.1) (m2o msg j.1) t, rtx (cbs j) (rS cbs yrB j.1).1 (rS cbs yrB j.1).2 t) (yB j t, yrB j t)) := by
         simp_rw [ms]; rw [scc]
     _ ≤ ∑ b : Fin (B + 1), η := sl fun b _ => hstep2 b
     _ = ((B + 1 : ℕ) : ℝ) * η := by simp
 have hM_pos : (0 : ℝ) < (M : ℝ) := by
   have : 0 < M := pow_pos (Nat.mul_pos hM1 hM2) _
   exact_mod_cast this
 have havg : ∑ cbs : Fin (B + 1) → CB, multiProb cbs * (((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0)) ≤ ((B + 1 : ℕ) : ℝ) * η := by
   calc ∑ cbs : Fin (B + 1) → CB, multiProb cbs * (((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0)) = ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ cbs : Fin (B + 1) → CB, multiProb cbs * ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dOf cbs y ≠ m then ∏ i : Fin N, W (eOf cbs m i, rOf cbs i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) := by
         simp_rw [← mul_assoc, mul_comm (multiProb _) ((1 : ℝ) / (M : ℝ)), mul_assoc, ← ms]
         congr 1; simp_rw [ms]; rw [scc]
     _ ≤ ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, (((B + 1 : ℕ) : ℝ) * η) := ml (sl fun m _ => hexp_m m) (by positivity)
     _ = ((B + 1 : ℕ) : ℝ) * η := by simp [sum_const]; field_simp [hM_pos.ne']
 obtain ⟨cbs, hcbs⟩ := exists_le_of_pmf_sum_le hmultiProb havg
 exact ⟨eOf cbs, rOf cbs, dOf cbs, hcbs⟩
lemma bm_le {X Xr Y Yr CB : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype CB] [Nonempty X] [Nonempty Xr] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {B n rem M1 M2 K Mr : ℕ} (hB : 2 ≤ B) (hn : 0 < n) (hM1 : 0 < M1) (hM2 : 0 < M2) (hK : 0 < K) (hMrp : 0 < Mr) (hMrl : Mr ≤ (M1 * M2) ^ (B - 1)) {cP : CB → ℝ} (hcP : iP cP) (tx : CB → Fin M1 → Fin M1 → Fin M2 → Fn n X) (rtx : CB → Fin M1 → Fin K → Fn n Xr) (rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K) (dec1 : CB → Fin M1 → Fin K → (Fn n Y) → Fin M1 × Fin M2) (dec2 : CB → Fin M1 → (Fn n Y) → Fin K) {η : ℝ} (hbl : ∀ (a0 : Fin M1) (k0 : Fin K) (a1 : Fin M1) (a2 : Fin M2), ∑ cb : CB, cP cb * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then 0 else ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i)) ≤ η) :
   let N := (B + 1) * n + rem
   ∃ (enc : Fin Mr → Fin N → X) (relay : ∀ i : Fin N, (Fin i.1 → Yr) → Xr) (dec : (Fin N → Y) → Fin Mr), ((1 : ℝ) / (Mr : ℝ)) * ∑ m : Fin Mr, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dec y ≠ m then ∏ i : Fin N, W (enc m i, relay i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ ((B + 1 : ℕ) : ℝ) * η := by
 intro N
 obtain ⟨enc0, relay0, dec0, herr0⟩ := bm_comp hW hB hn hM1 hM2 hK hcP tx rtx rE dec1 dec2 hbl
 let M := (M1 * M2) ^ (B - 1)
 have hM_pos : 0 < M := lll hMrp hMrl
 have hM_r : (0 : ℝ) < (M : ℝ) := ncp.mpr hM_pos
 have hMreq_r : (0 : ℝ) < (Mr : ℝ) := ncp.mpr hMrp
 let shift (s : Fin M) (m : Fin Mr) : Fin M := ⟨(m.1 + s.1) % M, Nat.mod_lt _ hM_pos⟩
 let unshift (s : Fin M) (m' : Fin M) : Fin Mr :=
   let d := (m'.1 + M - s.1) % M
   if h : d < Mr then ⟨d, h⟩ else ⟨0, hMrp⟩
 have hunshift_shift : ∀ (s : Fin M) (m : Fin Mr), unshift s (shift s m) = m := by
   intro s m
   have hmod : ((m.1 + s.1) % M + M - s.1) % M = m.1 := by
     have hm : m.1 < M := lll m.2 hMrl
     have hs : s.1 < M := s.2
     by_cases hsum : m.1 + s.1 < M
     · rw [Nat.mod_eq_of_lt hsum]
       have h1 : m.1 + s.1 + M - s.1 = m.1 + M := by omega
       rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
     · have h1 : (m.1 + s.1) % M = m.1 + s.1 - M := by
         have : m.1 + s.1 < 2 * M := by omega
         rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
       rw [h1]
       have h2 : m.1 + s.1 - M + M - s.1 = m.1 := by omega
       rw [h2, Nat.mod_eq_of_lt hm]
   dsimp [unshift, shift]
   simp only [hmod, m.2, dite_true]
 let errOf (m0 : Fin M) : ℝ := ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if dec0 y ≠ m0 then ∏ i : Fin N, W (enc0 m0 i, relay0 i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0)
 have hshift_le : ∀ (s : Fin M) (m : Fin Mr), ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if unshift s (dec0 y) ≠ m then ∏ i : Fin N, W (enc0 (shift s m) i, relay0 i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0) ≤ errOf (shift s m) := by
   intro s m
   dsimp only [errOf]
   refine sl fun yr _ => sl fun y _ => ?_
   by_cases hd : dec0 y = shift s m
   · simp [hd, hunshift_shift]
   · simp only [hd, ne_eq, not_false_eq_true, ite_true]; split
     · exact le_rfl
     · exact pn fun _ => hW.1 _ _
 have hsum_shift : ∀ m : Fin Mr, ∑ s : Fin M, errOf (shift s m) = ∑ m0 : Fin M, errOf m0 := by
   intro m
   let e : Fin M ≃ Fin M :=
     { toFun := fun s => shift s m, invFun := fun m0 => ⟨(m0.1 + M - m.1) % M, Nat.mod_lt _ hM_pos⟩, left_inv := fun s => by
         ext; dsimp [shift]
         have hm : m.1 < M := lll m.2 hMrl
         have hs : s.1 < M := s.2
         by_cases hsum : m.1 + s.1 < M
         · rw [Nat.mod_eq_of_lt hsum]
           have h1 : m.1 + s.1 + M - m.1 = s.1 + M := by omega
           rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
         · have h1 : (m.1 + s.1) % M = m.1 + s.1 - M := by
             rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
           rw [h1]
           have h2 : m.1 + s.1 - M + M - m.1 = s.1 := by omega
           rw [h2, Nat.mod_eq_of_lt hs], right_inv := fun m0 => by
         ext; dsimp [shift]
         have hm : m.1 < M := lll m.2 hMrl
         have hm0 : m0.1 < M := m0.2
         by_cases hge : m.1 ≤ m0.1
         · have h1 : (m0.1 + M - m.1) % M = m0.1 - m.1 := by
             have : m0.1 + M - m.1 = (m0.1 - m.1) + M := by omega
             rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
           rw [h1]; have : m.1 + (m0.1 - m.1) = m0.1 := by omega
           rw [this, Nat.mod_eq_of_lt hm0]
         · have h1 : (m0.1 + M - m.1) % M = m0.1 + M - m.1 := Nat.mod_eq_of_lt (by omega)
           rw [h1]; have : m.1 + (m0.1 + M - m.1) = m0.1 + M := by omega
           rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm0] }
   exact Equiv.sum_comp e errOf
 have hunif : iP (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) := ⟨fun _ => by positivity, by simp [sum_const]; field_simp [hM_r.ne']⟩
 have havg_s : ∑ s : Fin M, ((1 : ℝ) / (M : ℝ)) * (((1 : ℝ) / (Mr : ℝ)) * ∑ m : Fin Mr, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if unshift s (dec0 y) ≠ m then ∏ i : Fin N, W (enc0 (shift s m) i, relay0 i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0)) ≤ ((B + 1 : ℕ) : ℝ) * η := by
   calc ∑ s : Fin M, ((1 : ℝ) / (M : ℝ)) * (((1 : ℝ) / (Mr : ℝ)) * ∑ m : Fin Mr, ∑ yr : Fin N → Yr, ∑ y : Fin N → Y, (if unshift s (dec0 y) ≠ m then ∏ i : Fin N, W (enc0 (shift s m) i, relay0 i (fun j => yr ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i, yr i) else 0)) ≤ ∑ s : Fin M, ((1 : ℝ) / (M : ℝ)) * (((1 : ℝ) / (Mr : ℝ)) * ∑ m : Fin Mr, errOf (shift s m)) := sl fun s _ => ml (ml (sl fun m _ => hshift_le s m) (by positivity)) (by positivity)
     _ = ((1 : ℝ) / (Mr : ℝ)) * ∑ m : Fin Mr, (((1 : ℝ) / (M : ℝ)) * ∑ s : Fin M, errOf (shift s m)) := by
         simp_rw [ms]; rw [scc]
         refine sc fun m _ => sc fun s _ => by ring
     _ = ((1 : ℝ) / (M : ℝ)) * ∑ m0 : Fin M, errOf m0 := by
         simp_rw [hsum_shift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
         field_simp [hMreq_r.ne']
     _ ≤ ((B + 1 : ℕ) : ℝ) * η := herr0
 obtain ⟨s, hs⟩ := exists_le_of_pmf_sum_le hunif havg_s
 exact ⟨fun m => enc0 (shift s m), relay0, fun y => unshift s (dec0 y), hs⟩
noncomputable def cK {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) (b0 : β) : α → β → ℝ :=
 let pA := push Prod.fst P
 fun a b => if pA a = 0 then (if b = b0 then 1 else 0) else P (a, b) / pA a
lemma push_fst_eq_sum {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) (a : α) :
   push Prod.fst P a = ∑ b : β, P (a, b) := by
 unfold push; rw [spt, sum_eq_single a]
 · simp
 · intro a' _ ha'; exact sz0 fun _ => by simp [ha']
 · exact nu
lemma cK_K {α β : Type*} [Fintype α] [Fintype β] {P : α × β → ℝ} (hP : iP P) (b0 : β) : iK (cK P b0) := by
 have hpA := pPmf Prod.fst hP
 refine ⟨fun a b => ?_, fun a => ?_⟩
 · dsimp [cK]; split
   · split <;> norm_num
   · exact div_nonneg (hP.1 _) (hpA.1 _)
 · dsimp [cK]
   by_cases h0 : push Prod.fst P a = 0
   · simp [h0]
   · simp only [h0, ite_false, ← Finset.sum_div, ← push_fst_eq_sum, div_self h0]
lemma mcK {α β : Type*} [Fintype α] [Fintype β] {P : α × β → ℝ} (hP : iP P) (b0 : β) (a : α) (b : β) :
   push Prod.fst P a * cK P b0 a b = P (a, b) := by
 dsimp [cK]
 by_cases h0 : push Prod.fst P a = 0
 · simp only [h0, ite_true, zero_mul]
   have hle : P (a, b) ≤ push Prod.fst P a := le_push_self hP.1 Prod.fst (a, b)
   linarith [hP.1 (a, b)]
 · simp only [h0, ite_false]
   exact mul_div_cancel₀ _ h0
lemma sp1 {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {p : ι → α → ℝ} (hp : ∀ i, iP (p i)) (i0 : ι) (g : α → ℝ) : ∑ f : ι → α, (∏ i : ι, p i (f i)) * g (f i0) = ∑ x : α, p i0 x * g x := by
 have hfact : ∑ f : ι → α, (∏ i : ι, p i (f i)) * g (f i0) = ∏ i : ι, ∑ x : α, p i x * (if i = i0 then g x else 1) := by
   rw [Fintype.prod_sum]
   refine sc fun f _ => ?_
   have hprod : ∏ i : ι, (if i = i0 then g (f i) else 1) = g (f i0) := by
     rw [Finset.prod_eq_single i0]
     · simp
     · intro i _ hi; simp [hi]
     · exact nu
   rw [← hprod, ← prod_mul_distrib]
 rw [hfact, ← Finset.mul_prod_erase _ _ (mem_univ i0)]
 have hrest : ∏ i ∈ univ.erase i0, ∑ x : α, p i x * (if i = i0 then g x else 1) = 1 := by
   refine p1 fun i hi => ?_
   have hii : i ≠ i0 := (mem_erase.mp hi).1
   simp [hii, (hp i).2]
 rw [hrest, mul_one]; simp
lemma sp2 {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {p : ι → α → ℝ} (hp : ∀ i, iP (p i)) {i1 i2 : ι} (hne : i1 ≠ i2) (g : α → α → ℝ) : ∑ f : ι → α, (∏ i : ι, p i (f i)) * g (f i1) (f i2) = ∑ x1 : α, p i1 x1 * ∑ x2 : α, p i2 x2 * g x1 x2 := by
 let e : (ι → α) ≃ α × α × ({i : ι // i ≠ i1 ∧ i ≠ i2} → α) :=
   { toFun := fun f => (f i1, f i2, fun i => f i.1), invFun := fun t i => if h1 : i = i1 then t.1 else if h2 : i = i2 then t.2.1 else t.2.2 ⟨i, h1, h2⟩, left_inv := fun f => by ext i; by_cases h1 : i = i1; subst h1; simp; by_cases h2 : i = i2; subst h2; simp [h1]; simp [h1, h2], right_inv := fun ⟨x1, x2, r⟩ => by
       refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) (funext fun ⟨i, h1, h2⟩ => by simp [h1, h2])) }
 rw [← Equiv.sum_comp e.symm, spt]
 refine sc fun x1 _ => ?_
 rw [spt, ms]
 refine sc fun x2 _ => ?_
 have hsplit : ∀ r : {i : ι // i ≠ i1 ∧ i ≠ i2} → α, (∏ i : ι, p i (e.symm (x1, x2, r) i)) * g (e.symm (x1, x2, r) i1) (e.symm (x1, x2, r) i2) = (p i1 x1 * (p i2 x2 * g x1 x2)) * ∏ i : {i : ι // i ≠ i1 ∧ i ≠ i2}, p i.1 (r i) := by
   intro r
   have h1 : e.symm (x1, x2, r) i1 = x1 := by simp [e]
   have h2 : e.symm (x1, x2, r) i2 = x2 := by simp [e, hne.symm]
   rw [h1, h2]
   have hprod : ∏ i : ι, p i (e.symm (x1, x2, r) i) = p i1 x1 * p i2 x2 * ∏ i : {i : ι // i ≠ i1 ∧ i ≠ i2}, p i.1 (r i) := by
     rw [← Finset.mul_prod_erase _ _ (mem_univ i1), h1]
     have hi2_mem : i2 ∈ univ.erase i1 := mem_erase.mpr ⟨hne.symm, mem_univ i2⟩
     rw [← Finset.mul_prod_erase _ _ hi2_mem, h2, ← mul_assoc]
     congr 1
     refine Finset.prod_bij (fun i hi => ⟨i, (mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1⟩) (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨i, h1', h2'⟩ _ => ⟨i, mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', mem_univ i⟩⟩, rfl⟩) (fun i hi => by
         have h1' : i ≠ i1 := (mem_erase.mp (mem_erase.mp hi).2).1
         have h2' : i ≠ i2 := (mem_erase.mp hi).1
         simp [e, h1', h2'])
   rw [hprod]; ring
 simp_rw [hsplit, ← ms]
 have hrest : ∑ r : {i : ι // i ≠ i1 ∧ i ≠ i2} → α, ∏ i : {i : ι // i ≠ i1 ∧ i ≠ i2}, p i.1 (r i) = 1 := by rw [← Fintype.prod_sum]; exact p1 fun i _ => (hp i.1).2
 rw [hrest, mul_one]
lemma spe {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → ℝ) (i0 : ι) (g : (ι → α) → ℝ) : ∑ f : ι → α, (∏ i : ι, p i (f i)) * g f = ∑ r : {i : ι // i ≠ i0} → α, (∏ i : {i : ι // i ≠ i0}, p i.1 (r i)) * ∑ x : α, p i0 x * g (fun i => if h : i = i0 then x else r ⟨i, h⟩) := by
 let e : (ι → α) ≃ α × ({i : ι // i ≠ i0} → α) :=
   { toFun := fun f => (f i0, fun i => f i.1), invFun := fun t i => if h : i = i0 then t.1 else t.2 ⟨i, h⟩, left_inv := fun f => by ext i; by_cases h : i = i0; subst h; simp; simp [h], right_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun ⟨i, h⟩ => by simp [h]) }
 rw [← Equiv.sum_comp e.symm, spt, scc]
 refine sc fun r _ => ?_
 rw [ms]
 refine sc fun x _ => ?_
 have hprod : ∏ i : ι, p i (e.symm (x, r) i) = p i0 x * ∏ i : {i : ι // i ≠ i0}, p i.1 (r i) := by
   rw [← Finset.mul_prod_erase _ _ (mem_univ i0)]
   have h0 : e.symm (x, r) i0 = x := by simp [e]
   rw [h0]; congr 1
   refine Finset.prod_bij (fun i hi => ⟨i, (mem_erase.mp hi).1⟩) (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨i, hi⟩ _ => ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, rfl⟩) (fun i hi => by have hne : i ≠ i0 := (mem_erase.mp hi).1; simp [e, hne])
 rw [hprod]; dsimp [e]; ring
lemma cE_cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {P : α × β × γ → ℝ} (hP : iP P) (a0 : α) (b0 : β) :
   let pC := push (fun t : α × β × γ => t.2.2) P
   let pCA := push (fun t : α × β × γ => (t.2.2, t.1)) P
   let pCB := push (fun t : α × β × γ => (t.2.2, t.2.1)) P
   let pCAB := push (fun t : α × β × γ => (t.2.2, (t.1, t.2.1))) P
   cE pC (cK pCA a0) + cE pC (cK pCB b0) - cE pC (cK pCAB (a0, b0)) = cmi P := by
 intro pC pCA pCB pCAB
 have hpC : iP pC := pPmf _ hP
 have hpCA : iP pCA := pPmf _ hP
 have hpCB : iP pCB := pPmf _ hP
 have hpCAB : iP pCAB := pPmf _ hP
 have h1 : (fun p : γ × α => pC p.1 * cK pCA a0 p.1 p.2) = pCA := by
   ext ⟨c, a⟩
   have : pC c = push Prod.fst pCA c := by dsimp [pC, pCA]; rw [pc]; rfl
   rw [this, mcK hpCA]
 have h2 : (fun p : γ × β => pC p.1 * cK pCB b0 p.1 p.2) = pCB := by
   ext ⟨c, b⟩
   have : pC c = push Prod.fst pCB c := by dsimp [pC, pCB]; rw [pc]; rfl
   rw [this, mcK hpCB]
 have h3 : (fun p : γ × α × β => pC p.1 * cK pCAB (a0, b0) p.1 p.2) = pCAB := by
   ext ⟨c, ab⟩
   have : pC c = push Prod.fst pCAB c := by dsimp [pC, pCAB]; rw [pc]; rfl
   rw [this, mcK hpCAB]
 rw [cE_sub hpC (cK_K hpCA a0), cE_sub hpC (cK_K hpCB b0), cE_sub hpC (cK_K hpCAB (a0, b0)), h1, h2, h3]
 unfold cmi
 have he1 : ent pCA = ent (push (fun t : α × β × γ => (t.1, t.2.2)) P) := by
   have : pCA = push (eP α γ) (push (fun t : α × β × γ => (t.1, t.2.2)) P) := by dsimp [pCA]; rw [pc]; rfl
   rw [this, ent_push_equiv]
 have he2 : ent pCB = ent (push (fun t : α × β × γ => (t.2.1, t.2.2)) P) := by
   have : pCB = push (eP β γ) (push (fun t : α × β × γ => (t.2.1, t.2.2)) P) := by dsimp [pCB]; rw [pc]; rfl
   rw [this, ent_push_equiv]
 have he3 : ent pCAB = ent P := by
   let e : (α × β × γ) ≃ (γ × α × β) :=
     ⟨fun t => (t.2.2, (t.1, t.2.1)), fun t => (t.2.1, t.2.2, t.1), fun _ => rfl, fun _ => rfl⟩
   exact ent_push_equiv e P
 rw [he1, he2, he3]; ring
lemma cE_pk {Q α β γ : Type*} [Fintype Q] [Fintype α] [Fintype β] [Fintype γ] {pQ : Q → ℝ} (hpQ : iP pQ) {K1 : Q → α → ℝ} (hK1 : iK K1) (f : Q × α → γ) {K2 : γ → β → ℝ} (hK2 : iK K2) :
   let K : Q → α × β → ℝ := fun q ab => K1 q ab.1 * K2 (f (q, ab.1)) ab.2
   let pQA : Q × α → ℝ := fun p => pQ p.1 * K1 p.1 p.2
   cE pQ K = cE pQ K1 + cE (push f pQA) K2 := by
 intro K pQA
 have hK : iK K := by
   refine ⟨fun q ab => mn (hK1.1 q ab.1) (hK2.1 _ ab.2), fun q => ?_⟩
   rw [spt]
   calc ∑ a : α, ∑ b : β, K1 q a * K2 (f (q, a)) b = ∑ a : α, K1 q a * ∑ b : β, K2 (f (q, a)) b := sc fun _ _ => (ms _ _ _).symm
     _ = ∑ a : α, K1 q a := by simp_rw [hK2.2, mul_one]
     _ = 1 := hK1.2 q
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 suffices h : cE pQ K * Real.log 2 = cE pQ K1 * Real.log 2 + cE (push f pQA) K2 * Real.log 2 by
   nlinarith
 have hsum_K : cE pQ K * Real.log 2 = ∑ q : Q, ∑ a : α, ∑ b : β, if pQ q * K1 q a * K2 (f (q, a)) b = 0 then 0 else -(pQ q * K1 q a * K2 (f (q, a)) b * (Real.log (K1 q a) + Real.log (K2 (f (q, a)) b))) := by
   unfold cE ent; rw [sm]
   refine sc fun q _ => ?_
   rw [spt, mul_assoc, sm, ms]
   refine sc fun a _ => ?_
   rw [sm, ms]
   refine sc fun b _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   dsimp [K]
   by_cases h0 : pQ q * K1 q a * K2 (f (q, a)) b = 0
   · simp only [h0, ite_true]
     rcases mul_eq_zero.mp h0 with h1 | h2
     · rcases mul_eq_zero.mp h1 with hq | hk1
       · simp [hq]
       · simp [hk1]
     · simp [h2]
   · simp only [h0, ite_false]
     have hk1 : K1 q a ≠ 0 := fun h => h0 (by simp [h])
     have hk2 : K2 (f (q, a)) b ≠ 0 := fun h => h0 (by simp [h])
     rw [Real.log_mul hk1 hk2]; ring
 have hsum_K1 : cE pQ K1 * Real.log 2 = ∑ q : Q, ∑ a : α, ∑ b : β, if pQ q * K1 q a * K2 (f (q, a)) b = 0 then 0 else -(pQ q * K1 q a * K2 (f (q, a)) b * Real.log (K1 q a)) := by
   unfold cE ent; rw [sm]
   refine sc fun q _ => ?_
   rw [mul_assoc, sm, ms]
   refine sc fun a _ => ?_
   rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog]
   by_cases h1 : pQ q * K1 q a = 0
   · have hL : pQ q * (-(K1 q a * Real.log (K1 q a))) = 0 := by
       rcases mul_eq_zero.mp h1 with hq | hk1
       · simp [hq]
       · simp [hk1]
     rw [neg_mul, hL]
     exact (sz0 fun b => by simp [h1]).symm
   · rw [neg_mul]
     calc pQ q * -(K1 q a * Real.log (K1 q a)) = -(pQ q * K1 q a * Real.log (K1 q a)) * ∑ b : β, K2 (f (q, a)) b := by rw [hK2.2, mul_one]; ring
       _ = ∑ b : β, -(pQ q * K1 q a * K2 (f (q, a)) b * Real.log (K1 q a)) := by rw [ms]; refine sc fun b _ => by ring
       _ = ∑ b : β, if pQ q * K1 q a * K2 (f (q, a)) b = 0 then 0 else -(pQ q * K1 q a * K2 (f (q, a)) b * Real.log (K1 q a)) := by
           refine sc fun b _ => ?_
           by_cases hk2 : K2 (f (q, a)) b = 0 <;> simp [h1, hk2]
 have hsum_K2 : cE (push f pQA) K2 * Real.log 2 = ∑ q : Q, ∑ a : α, ∑ b : β, if pQ q * K1 q a * K2 (f (q, a)) b = 0 then 0 else -(pQ q * K1 q a * K2 (f (q, a)) b * Real.log (K2 (f (q, a)) b)) := by
   unfold cE ent push; rw [sm]
   calc ∑ c : γ, (∑ p : Q × α, if f p = c then pQA p else 0) * (∑ b : β, Real.negMulLog (K2 c b) / Real.log 2) * Real.log 2 = ∑ c : γ, ∑ p : Q × α, (if f p = c then pQA p * ∑ b : β, -(K2 c b * Real.log (K2 c b)) else 0) := by
         refine sc fun c _ => ?_
         rw [mul_assoc, sm]
         refine sc fun p _ => ?_
         split
         · rw [sm]; congr 1
           refine sc fun b _ => ?_
           rw [div_mul_cancel₀ _ hlog2.ne', Real.negMulLog, neg_mul]
         · simp
     _ = ∑ p : Q × α, ∑ c : γ, (if f p = c then pQA p * ∑ b : β, -(K2 c b * Real.log (K2 c b)) else 0) := scc
     _ = ∑ p : Q × α, pQA p * ∑ b : β, -(K2 (f p) b * Real.log (K2 (f p) b)) := by
         refine sc fun p _ => ?_
         rw [sum_eq_single (f p)]
         · simp
         · intro c _ hc; simp [Ne.symm hc]
         · exact nu
     _ = ∑ q : Q, ∑ a : α, ∑ b : β, if pQ q * K1 q a * K2 (f (q, a)) b = 0 then 0 else -(pQ q * K1 q a * K2 (f (q, a)) b * Real.log (K2 (f (q, a)) b)) := by
         rw [spt]
         refine sc fun q _ => sc fun a _ => ?_
         rw [ms]
         refine sc fun b _ => ?_
         dsimp [pQA]
         by_cases h0 : pQ q * K1 q a * K2 (f (q, a)) b = 0
         · simp only [h0, ite_true]
           rcases mul_eq_zero.mp h0 with h1 | h2
           · rw [h1]; simp
           · simp [h2]
         · simp only [h0, ite_false]; ring
 rw [hsum_K, hsum_K1, hsum_K2, ← sum_add_distrib]
 refine sc fun q _ => ?_
 rw [← sum_add_distrib]
 refine sc fun a _ => ?_
 rw [← sum_add_distrib]
 refine sc fun b _ => ?_
 by_cases h0 : pQ q * K1 q a * K2 (f (q, a)) b = 0 <;> simp [h0]; ring
lemma fo_bb {α : Type*} [Fintype α] {K S : ℕ} {p : Fin K × Fin S → α → ℝ} (hp : ∀ ks, iP (p ks)) (T : Fin K × Fin S → α → Prop) (Q : Fin K × Fin S → α → Prop) {q_bound : ℝ} (hq_nn : 0 ≤ q_bound) (hq : ∀ ks, ∑ x : α, (if Q ks x then p ks x else 0) ≤ q_bound) :
   let ord (ks : Fin K × Fin S) : ℕ := (finProdFinEquiv ks).1
   let isFirst (f : Fin K × Fin S → α) (ks : Fin K × Fin S) : Prop := T ks (f ks) ∧ ∀ ks' : Fin K × Fin S, ord ks' < ord ks → ¬ T ks' (f ks')
   ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (if ∃ (kh : Fin K × Fin S) (s' : Fin S), isFirst f kh ∧ s' ≠ kh.2 ∧ Q (kh.1, s') (f (kh.1, s')) then (1 : ℝ) else 0) ≤ (S : ℝ) * q_bound := by
 intro ord isFirst
 let firstOther (ks' : Fin K × Fin S) (f : Fin K × Fin S → α) : Prop := ∃ s : Fin S, s ≠ ks'.2 ∧ T (ks'.1, s) (f (ks'.1, s)) ∧ ∀ ks0 : Fin K × Fin S, ord ks0 < ord (ks'.1, s) → ks0 ≠ ks' → ¬ T ks0 (f ks0)
 have hun : ∀ f : Fin K × Fin S → α, (if ∃ (kh : Fin K × Fin S) (s' : Fin S), isFirst f kh ∧ s' ≠ kh.2 ∧ Q (kh.1, s') (f (kh.1, s')) then (1 : ℝ) else 0) ≤ ∑ ks' : Fin K × Fin S, if firstOther ks' f ∧ Q ks' (f ks') then (1 : ℝ) else 0 := by
   intro f
   by_cases hex : ∃ (kh : Fin K × Fin S) (s' : Fin S), isFirst f kh ∧ s' ≠ kh.2 ∧ Q (kh.1, s') (f (kh.1, s'))
   · simp only [hex, ite_true]
     obtain ⟨kh, s', hfirst, hsne, hQ⟩ := hex
     let ks' : Fin K × Fin S := (kh.1, s')
     have hfo : firstOther ks' f := ⟨kh.2, hsne.symm, hfirst.1, fun ks0 hlt _ => hfirst.2 ks0 hlt⟩
     calc (1 : ℝ) = (if firstOther ks' f ∧ Q ks' (f ks') then (1 : ℝ) else 0) := by simp [ks', hfo, hQ]
       _ ≤ ∑ ks'' : Fin K × Fin S, if firstOther ks'' f ∧ Q ks'' (f ks'') then (1 : ℝ) else 0 := single_le_sum (f := fun ks'' => if firstOther ks'' f ∧ Q ks'' (f ks'') then (1 : ℝ) else 0) (fun _ _ => by split <;> norm_num) (mem_univ ks')
   · simp only [hex, ite_false]
     exact sum_nonneg fun _ _ => by split <;> norm_num
 have hfo_imp : ∀ (ks' : Fin K × Fin S) (f : Fin K × Fin S → α), firstOther ks' f → ∃ s0 : Fin S, isFirst f (ks'.1, s0) := by
   intro ks' f ⟨s, hsne, hTs, hmin⟩
   by_cases hTks' : T ks' (f ks') ∧ ∀ ks0 : Fin K × Fin S, ord ks0 < ord ks' → ¬ T ks0 (f ks0)
   · exact ⟨ks'.2, hTks'⟩
   · by_cases hlt : ord ks' < ord (ks'.1, s) ∧ T ks' (f ks')
     · -- Wait: `ks'` is earlier than `(ks'.1, s)` and satisfies `T`, so some `ks0` with `ord ks0 ≤ ord ks'` is first;
       have hmin' : ∀ ks0 : Fin K × Fin S, ord ks0 < ord ks' → ¬ T ks0 (f ks0) := fun ks0 h0 => hmin ks0 (lt_trans h0 hlt.1) (fun heq => by rw [heq] at h0; exact lt_irrefl _ h0)
       exact ⟨ks'.2, hlt.2, hmin'⟩
     · -- Otherwise, `¬ (ord ks' < ord (ks'.1, s) ∧ T ks' (f ks'))`, so `(ks'.1, s)` itself is first!
       refine ⟨s, hTs, fun ks0 h0 => ?_⟩
       by_cases hks0 : ks0 = ks'
       · subst hks0; intro hT; exact hlt ⟨h0, hT⟩
       · exact hmin ks0 h0 hks0
 have htm : ∀ ks' : Fin K × Fin S, ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (if firstOther ks' f ∧ Q ks' (f ks') then (1 : ℝ) else 0) ≤ (∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (if ∃ s0 : Fin S, isFirst f (ks'.1, s0) then (1 : ℝ) else 0)) * q_bound := by
   intro ks'
   refine le_trans (le_of_eq (spe p ks' _)) ?_
   refine le_trans ?_ (le_of_eq (congrArg (· * q_bound) (spe p ks' _).symm))
   have hind : ∀ (r : {ks : Fin K × Fin S // ks ≠ ks'} → α) (x1 x2 : α), firstOther ks' (fun ks => if h : ks = ks' then x1 else r ⟨ks, h⟩) ↔ firstOther ks' (fun ks => if h : ks = ks' then x2 else r ⟨ks, h⟩) := by
     intro r x1 x2
     dsimp only [firstOther]
     refine exists_congr fun s => and_congr_right fun hsne => ?_
     have hne1 : (ks'.1, s) ≠ ks' := fun h => hsne (congrArg Prod.snd h)
     simp only [hne1, dite_false]
     refine and_congr_right fun _ => forall_congr' fun ks0 => forall_congr' fun _ => forall_congr' fun hks0 => ?_
     simp [hks0]
   have hstep1 : ∀ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, ∑ x : α, p ks' x * (if firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) ∧ Q ks' x then (1 : ℝ) else 0) ≤ (∑ x : α, p ks' x * (if firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) then (1 : ℝ) else 0)) * q_bound := by
     intro r
     have hneA : Nonempty α := iP_ne (hp ks')
     let x0 : α := Classical.choice hneA
     by_cases hfo0 : firstOther ks' (fun ks => if h : ks = ks' then x0 else r ⟨ks, h⟩)
     · have hfoAll : ∀ x : α, firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) := fun x => (hind r x x0).mpr hfo0
       simp_rw [hfoAll, true_and, ite_true, mul_one, (hp ks').2, one_mul]
       calc ∑ x : α, p ks' x * (if Q ks' x then (1 : ℝ) else 0) = ∑ x : α, if Q ks' x then p ks' x else 0 := sc fun x _ => by split <;> simp
         _ ≤ q_bound := hq ks'
     · have hfoNone : ∀ x : α, ¬ firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) := fun x h => hfo0 ((hind r x x0).mp h)
       simp [hfoNone]
   have hcalc : ∑ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, (∏ ks : {ks : Fin K × Fin S // ks ≠ ks'}, p ks.1 (r ks)) * ∑ x : α, p ks' x * (if firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) ∧ Q ks' x then (1 : ℝ) else 0) ≤ (∑ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, (∏ ks : {ks : Fin K × Fin S // ks ≠ ks'}, p ks.1 (r ks)) * ∑ x : α, p ks' x * (if ∃ s0 : Fin S, isFirst (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) (ks'.1, s0) then (1 : ℝ) else 0)) * q_bound := by
     calc ∑ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, (∏ ks : {ks : Fin K × Fin S // ks ≠ ks'}, p ks.1 (r ks)) * ∑ x : α, p ks' x * (if firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) ∧ Q ks' x then (1 : ℝ) else 0) ≤ ∑ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, (∏ ks : {ks : Fin K × Fin S // ks ≠ ks'}, p ks.1 (r ks)) * ((∑ x : α, p ks' x * (if firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) then (1 : ℝ) else 0)) * q_bound) := sl fun r _ => ml (hstep1 r) (prod_nonneg fun ks _ => (hp ks.1).1 _)
       _ = (∑ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, (∏ ks : {ks : Fin K × Fin S // ks ≠ ks'}, p ks.1 (r ks)) * ∑ x : α, p ks' x * (if firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) then (1 : ℝ) else 0)) * q_bound := by simp_rw [← mul_assoc, ← sm]
       _ ≤ (∑ r : {ks : Fin K × Fin S // ks ≠ ks'} → α, (∏ ks : {ks : Fin K × Fin S // ks ≠ ks'}, p ks.1 (r ks)) * ∑ x : α, p ks' x * (if ∃ s0 : Fin S, isFirst (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) (ks'.1, s0) then (1 : ℝ) else 0)) * q_bound := by
           refine mr (sl fun r _ => ml (sl fun x _ => ml ?_ ((hp ks').1 x)) (prod_nonneg fun ks _ => (hp ks.1).1 _)) hq_nn
           by_cases hfo : firstOther ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩)
           · have h1 := hfo_imp ks' (fun ks => if h : ks = ks' then x else r ⟨ks, h⟩) hfo
             simp [hfo, h1]
           · simp only [hfo, ite_false]; split <;> norm_num
   simpa only [dite_true] using hcalc
 have huniq : ∀ f : Fin K × Fin S → α, ∑ k : Fin K, (if ∃ s0 : Fin S, isFirst f (k, s0) then (1 : ℝ) else 0) ≤ 1 := by
   intro f
   by_cases hex : ∃ k : Fin K, ∃ s0 : Fin S, isFirst f (k, s0)
   · obtain ⟨k0, s0, h0⟩ := hex
     have hsingle : ∀ k : Fin K, k ≠ k0 → ¬ ∃ s1 : Fin S, isFirst f (k, s1) := by
       intro k hk ⟨s1, h1⟩
       have hne : (k, s1) ≠ (k0, s0) := fun h => hk (congrArg Prod.fst h)
       have hord_ne : ord (k, s1) ≠ ord (k0, s0) := fun h => hne (finProdFinEquiv.injective (Fin.ext h))
       rcases lt_or_gt_of_ne hord_ne with hlt | hgt
       · exact h0.2 (k, s1) hlt h1.1
       · exact h1.2 (k0, s0) hgt h0.1
     rw [sum_eq_single k0]
     · rw [if_pos ⟨s0, h0⟩]
     · intro k _ hk; simp [hsingle k hk]
     · exact nu
   · push Not at hex
     simp [hex]
 calc ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (if ∃ (kh : Fin K × Fin S) (s' : Fin S), isFirst f kh ∧ s' ≠ kh.2 ∧ Q (kh.1, s') (f (kh.1, s')) then (1 : ℝ) else 0) ≤ ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * ∑ ks' : Fin K × Fin S, if firstOther ks' f ∧ Q ks' (f ks') then (1 : ℝ) else 0 := sl fun f _ => ml (hun f) (prod_nonneg fun ks _ => (hp ks).1 _)
   _ = ∑ ks' : Fin K × Fin S, ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (if firstOther ks' f ∧ Q ks' (f ks') then (1 : ℝ) else 0) := by simp_rw [ms]; rw [scc]
   _ ≤ ∑ ks' : Fin K × Fin S, (∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (if ∃ s0 : Fin S, isFirst f (ks'.1, s0) then (1 : ℝ) else 0)) * q_bound := sl fun ks' _ => htm ks'
   _ = (∑ s' : Fin S, ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * ∑ k : Fin K, (if ∃ s0 : Fin S, isFirst f (k, s0) then (1 : ℝ) else 0)) * q_bound := by
       rw [← sm]; congr 1
       rw [spt, scc]
       refine sc fun s' _ => ?_
       rw [scc]
       refine sc fun f _ => (ms _ _ _).symm
   _ ≤ (∑ s' : Fin S, ∑ f : Fin K × Fin S → α, (∏ ks : Fin K × Fin S, p ks (f ks)) * (1 : ℝ)) * q_bound := mr (sl fun _ _ => sl fun f _ => ml (huniq f) (prod_nonneg fun ks _ => (hp ks).1 _)) hq_nn
   _ = (S : ℝ) * q_bound := by
       have hsum1 : ∑ f : Fin K × Fin S → α, ∏ ks : Fin K × Fin S, p ks (f ks) = 1 := by rw [← Fintype.prod_sum]; exact p1 fun ks _ => (hp ks).2
       simp [hsum1]
lemma ent_sub_of_cmi_zero {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {P : α × β × γ → ℝ} (h0 : cmi P = 0) : ent P - ent (push (fun t : α × β × γ => (t.1, t.2.2)) P) = ent (push (fun t : α × β × γ => (t.2.1, t.2.2)) P) - ent (push (fun t : α × β × γ => t.2.2) P) := by
 unfold cmi at h0; linarith
lemma epce {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (P : α → ℝ) {f : α → β} {g : α → γ} (e : β ≃ γ) (hfg : ∀ a, g a = e (f a)) : ent (push g P) = ent (push f P) := by
 have h : push g P = push e (push f P) := by rw [pc]; congr 1; ext a; exact hfg a
 rw [h, ent_push_equiv]
set_option maxHeartbeats 600000 in
lemma t7_e1 {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) (xr0 : Xr) (w0 : Wa) (u0 : U) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Kc1 : Q → (Wa × U × X × Xr × V) → ℝ := fun q s => pW q s.1 * pU (s.1, q) s.2.1 * pX (s.2.1, q) s.2.2.1 * pXr (s.1, q) s.2.2.2.1 * KV (s.2.1, s.2.2.2.1, q) s.2.2.2.2
   let K_Y1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) y0
   let K_J1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((w0, u0, x0, xr0, v0), y0)
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let Kc2 : (Q × U × Xr) → (X × V) → ℝ := fun s xv => pX (s.2.1, s.1) xv.1 * KV (s.2.1, s.2.2, s.1) xv.2
   let KY2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) y0
   let KJ2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, v0), y0)
   let Pd := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J
   let Kc3 : (Q × Wa × U) → (X × Xr × V) → ℝ := fun s xxrv => pX (s.2.2, s.1) xxrv.1 * pXr (s.2.1, s.1) xxrv.2.1 * KV (s.2.2, xxrv.2.1, s.1) xxrv.2.2
   let K_Y3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) y0
   let K_J3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, xr0, v0), y0)
   let IXXY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) J)
   let IVYr := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J)
   let IYVf := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
   let IXVY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J)
   let IYVc := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
   let IXrY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J)
   cE pQ Kc1 + cE pQ K_Y1 - cE pQ K_J1 = IXXY + IVYr - IYVf ∧ cE P2 Kc2 + cE P2 KY2 - cE P2 KJ2 = IXVY + IVYr - IYVc ∧ IXrY + IXVY + IVYr - IYVc ≤ cE Pd Kc3 + cE Pd K_Y3 - cE Pd K_J3 := by
 intro J KV Kc1 K_Y1 K_J1 P2 Kc2 KY2 KJ2 Pd Kc3 K_Y3 K_J3 IXXY IVYr IYVf IXVY IYVc IXrY
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 have hPQ_eq : push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J = pQ := by
   ext q; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q]
   · simp_rw [ite_true, ← ms, hpV.2, mul_one]
     simp_rw [← ms]
     have hW1 : ∀ x xr, ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := fun x xr => by simpa [spt] using hW.2 (x, xr)
     simp_rw [hW1, mul_one, ← ms, hpXr.2, mul_one, ← ms, hpX.2, mul_one, ← ms, hpU.2, mul_one, ← ms, hpW.2, mul_one]
   · intro q' _ hq'
     exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hP_QWUXrX_eq : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) J = fun p : Q × Wa × U × X × Xr => pQ p.1 * pW p.1 p.2.1 * pU (p.2.1, p.1) p.2.2.1 * pX (p.2.2.1, p.1) p.2.2.2.1 * pXr (p.2.1, p.1) p.2.2.2.2 := by
   ext ⟨q, w, u, x, xr⟩; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q]
   · rw [sum_eq_single w]
     · rw [sum_eq_single u]
       · rw [sum_eq_single x]
         · rw [sum_eq_single xr]
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             simp_rw [← ms]
             have hW1 : ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x, xr)
             rw [hW1, mul_one]
           · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
           · exact nu
         · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
         · exact nu
       · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
       · exact nu
     · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hci_WUY : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.1, t.2.2.1), t.2.2.2.2.2.1, (t.2.2.2.1, t.2.2.2.2.1, t.1))) J) = 0 := by
   let KY : X × Xr × Q → Y → ℝ := fun ⟨x, xr, _⟩ y => ∑ yr : Yr, W (x, xr) (y, yr)
   have hKY : iK KY := ⟨fun _ _ => sum_nonneg fun _ _ => hW.1 _ _, fun ⟨x, xr, _⟩ => by simpa [KY, spt] using hW.2 (x, xr)⟩
   let p1 : (Wa × U) × (X × Xr × Q) → ℝ := fun ⟨⟨w, u⟩, ⟨x, xr, q⟩⟩ => pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr
   refine cmi0_ci (pPmf _ hJ) hKY (p1 := p1) fun ⟨w, u⟩ y ⟨x, xr, q⟩ => ?_
   unfold push J thm7Joint; dsimp [p1, KY]; simp_rw [spt]
   rw [sum_eq_single q]
   · rw [sum_eq_single w]
     · rw [sum_eq_single u]
       · rw [sum_eq_single x]
         · rw [sum_eq_single xr]
           · rw [sum_eq_single y]
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]; rw [← ms]
             · intro y' _ hy'; exact sz2 fun _ _ =>by simp [hy']
             · exact nu
           · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
           · exact nu
         · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
         · exact nu
       · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
       · exact nu
     · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hci_XYV : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) = 0 := by
   let p1 : (X × Y) × (U × Xr × Yr × Q) → ℝ := fun ⟨⟨x, y⟩, ⟨u, xr, yr, q⟩⟩ => ∑ w : Wa, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr * W (x, xr) (y, yr)
   refine cmi0_ci (pPmf _ hJ) hpV (p1 := p1) fun ⟨x, y⟩ v ⟨u, xr, yr, q⟩ => ?_
   unfold push J thm7Joint; dsimp [p1]; rw [sm]; simp_rw [spt]
   rw [sum_eq_single q]
   · refine sc fun w _ => ?_
     rw [sum_eq_single u]
     · rw [sum_eq_single x]
       · rw [sum_eq_single xr]
         · rw [sum_eq_single y]
           · rw [sum_eq_single yr]
             · rw [sum_eq_single v]
               · simp
               · intro v' _ hv'; simp [hv']
               · exact nu
             · intro yr' _ hyr'; exact sz0 fun _ => by simp [hyr']
             · exact nu
           · intro y' _ hy'; exact sz2 fun _ _ =>by simp [hy']
           · exact nu
         · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
         · exact nu
       · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
       · exact nu
     · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hci_W_XYV : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J) = 0 := by
   let K3 : U × Xr × Q → X × Y × V → ℝ := fun ⟨u, xr, q⟩ ⟨x, y, v⟩ => ∑ yr : Yr, pX (u, q) x * W (x, xr) (y, yr) * pV (u, xr, yr, q) v
   have hK3 : iK K3 := by
     refine ⟨fun _ _ => sum_nonneg fun _ _ => mn (mn (hpX.1 _ _) (hW.1 _ _)) (hpV.1 _ _), fun ⟨u, xr, q⟩ => ?_⟩
     dsimp [K3]; simp_rw [spt]
     calc ∑ x : X, ∑ y : Y, ∑ v : V, ∑ yr : Yr, pX (u, q) x * W (x, xr) (y, yr) * pV (u, xr, yr, q) v = ∑ x : X, ∑ y : Y, ∑ yr : Yr, ∑ v : V, pX (u, q) x * W (x, xr) (y, yr) * pV (u, xr, yr, q) v := sc fun _ _ => sc fun _ _ => scc
       _ = ∑ x : X, pX (u, q) x * ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) := by
           refine sc fun x _ => ?_
           simp_rw [← ms, hpV.2, mul_one]
           simp_rw [← ms]
       _ = 1 := by
           have hW1 : ∀ x, ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := fun x => by simpa [spt] using hW.2 (x, xr)
           simp_rw [hW1, mul_one]; exact hpX.2 (u, q)
   let p1 : Wa × (U × Xr × Q) → ℝ := fun ⟨w, ⟨u, xr, q⟩⟩ => pQ q * pW q w * pU (w, q) u * pXr (w, q) xr
   refine cmi0_ci (pPmf _ hJ) hK3 (p1 := p1) fun w ⟨x, y, v⟩ ⟨u, xr, q⟩ => ?_
   unfold push J thm7Joint; dsimp [p1, K3]; rw [ms]; simp_rw [spt]
   rw [sum_eq_single q]
   · rw [sum_eq_single w]
     · rw [sum_eq_single u]
       · rw [sum_eq_single x]
         · rw [sum_eq_single xr]
           · rw [sum_eq_single y]
             · refine sc fun yr _ => ?_
               rw [sum_eq_single v]
               · simp; ring
               · intro v' _ hv'; simp [hv']
               · exact nu
             · intro y' _ hy'; exact sz2 fun _ _ =>by simp [hy']
             · exact nu
           · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
           · exact nu
         · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
         · exact nu
       · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
       · exact nu
     · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hci_WV_UXrXY : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = 0 := by
   let p_all := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, ((t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J
   have heq : cmi p_all = 0 := by
     let eB : (X × Y × V) ≃ ((X × Y) × V) := (Equiv.prodAssoc X Y V).symm
     have h1 : p_all = push (fun t : Wa × (X × Y × V) × (U × Xr × Q) => (eR Wa t.1, eB t.2.1, eR _ t.2.2)) (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
       dsimp [p_all, eB]; rw [pc]; rfl
     rw [h1, cmi_equiv, hci_W_XYV]
   have hcr := cmi_cr p_all
   have hnn1 : 0 ≤ cmi (push (fun t : Wa × ((X × Y) × V) × (U × Xr × Q) => (t.1, t.2.1.1, t.2.2)) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
   have hnn2 : 0 ≤ cmi (push (fun t : Wa × ((X × Y) × V) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
   have hzero2 : cmi (push (fun t : Wa × ((X × Y) × V) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all) = 0 := by linarith
   let eC : ((X × Y) × (U × Xr × Q)) ≃ (U × X × Xr × Y × Q) :=
     ⟨fun t => (t.2.1, t.1.1, t.2.2.1, t.1.2, t.2.2.2), fun t => ((t.2.1, t.2.2.2.1), (t.1, t.2.2.1, t.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
   have h2 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J =
       push (fun t : Wa × V × ((X × Y) × (U × Xr × Q)) => (eR Wa t.1, eR V t.2.1, eC t.2.2)) (push (fun t : Wa × ((X × Y) × V) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all) := by
     dsimp [p_all, eC]; rw [pc, pc]; rfl
   rw [h2, cmi_equiv, hzero2]
 have hci_YV : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) = 0 := by
   let p_all := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.2.2.2.1, t.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J
   have heq : cmi p_all = 0 := by
     have h1 : p_all = push (fun t : V × (X × Y) × (U × Xr × Yr × Q) => (eR V t.1, eP X Y t.2.1, eR _ t.2.2)) (push (fun t : (X × Y) × V × (U × Xr × Yr × Q) => (t.2.1, t.1, t.2.2)) (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J)) := by
       dsimp [p_all]; rw [pc, pc]; rfl
     rw [h1, cmi_equiv, cmi_symm, hci_XYV]
   have hcr := cmi_cr p_all
   have hnn1 : 0 ≤ cmi (push (fun t : V × (Y × X) × (U × Xr × Yr × Q) => (t.1, t.2.1.1, t.2.2)) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
   have hnn2 : 0 ≤ cmi (push (fun t : V × (Y × X) × (U × Xr × Yr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
   have hzero1 : cmi (push (fun t : V × (Y × X) × (U × Xr × Yr × Q) => (t.1, t.2.1.1, t.2.2)) p_all) = 0 := by linarith
   rw [← cmi_symm]
   have h2 : push (fun t : Y × V × (U × Xr × Yr × Q) => (t.2.1, t.1, t.2.2)) (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) =
       push (fun t : V × (Y × X) × (U × Xr × Yr × Q) => (t.1, t.2.1.1, t.2.2)) p_all := by
     dsimp [p_all]; rw [pc, pc]; rfl
   rw [h2, hzero1]
 have hci_XrU : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, (t.2.1, t.1))) J) = 0 := by
   let p1 : U × (Wa × Q) → ℝ := fun ⟨u, ⟨w, q⟩⟩ => pQ q * pW q w * pU (w, q) u
   refine cmi0_ci (pPmf _ hJ) hpXr (p1 := p1) fun u xr ⟨w, q⟩ => ?_
   unfold push J thm7Joint; dsimp [p1]; simp_rw [spt]
   rw [sum_eq_single q]
   · rw [sum_eq_single w]
     · rw [sum_eq_single u]
       · have hinner : ∀ x : X, ∑ xr' : Xr, ∑ y : Y, ∑ yr : Yr, ∑ v : V, (if (u, xr', w, q) = (u, xr, w, q) then pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr' * W (x, xr') (y, yr) * pV (u, xr', yr, q) v else 0) = pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr := by
           intro x
           rw [sum_eq_single xr]
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             simp_rw [← ms]
             have hW1 : ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x, xr)
             rw [hW1, mul_one]
           · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
           · exact nu
         simp_rw [hinner]
         calc ∑ x : X, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr = (pQ q * pW q w * pU (w, q) u * pXr (w, q) xr) * ∑ x : X, pX (u, q) x := by rw [ms]; refine sc fun _ _ => by ring
           _ = pQ q * pW q w * pU (w, q) u * pXr (w, q) xr := by rw [hpX.2, mul_one]
       · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
       · exact nu
     · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hci_XXr : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.1, (t.2.2.1, t.1))) J) = 0 := by
   let p1 : Xr × (U × Q) → ℝ := fun ⟨xr, ⟨u, q⟩⟩ => ∑ w : Wa, pQ q * pW q w * pU (w, q) u * pXr (w, q) xr
   refine cmi0_ci (pPmf _ hJ) hpX (p1 := p1) fun xr x ⟨u, q⟩ => ?_
   unfold push J thm7Joint; dsimp [p1]; rw [sm]; simp_rw [spt]
   rw [sum_eq_single q]
   · refine sc fun w _ => ?_
     rw [sum_eq_single u]
     · rw [sum_eq_single x]
       · rw [sum_eq_single xr]
         · simp_rw [ite_true, ← ms, hpV.2, mul_one]
           simp_rw [← ms]
           have hW1 : ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x, xr)
           rw [hW1, mul_one]; ring
         · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
         · exact nu
       · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
       · exact nu
     · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hcase1 : cE pQ Kc1 + cE pQ K_Y1 - cE pQ K_J1 = IXXY + IVYr - IYVf := by
   let K_WUXrX : Q → (Wa × U × X × Xr) → ℝ := fun q s => pW q s.1 * pU (s.1, q) s.2.1 * pX (s.2.1, q) s.2.2.1 * pXr (s.1, q) s.2.2.2
   have hK_WUXrX : iK K_WUXrX := by
     refine ⟨fun q s => mn (mn (mn (hpW.1 _ _) (hpU.1 _ _)) (hpX.1 _ _)) (hpXr.1 _ _), fun q => ?_⟩
     dsimp [K_WUXrX]; simp_rw [spt, ← ms, hpXr.2, mul_one, ← ms, hpX.2, mul_one, ← ms, hpU.2, mul_one, hpW.2]
   let e1 : (Wa × U × X × Xr × V) ≃ ((Wa × U × X × Xr) × V) :=
     ⟨fun s => ((s.1, s.2.1, s.2.2.1, s.2.2.2.1), s.2.2.2.2), fun s => (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2, s.2), fun _ => rfl, fun _ => rfl⟩
   have hcond1 : cE pQ Kc1 = (ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) J) - ent pQ) + (ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) - ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J)) := by
     have heqK : cE pQ Kc1 = cE pQ (fun q (p : (Wa × U × X × Xr) × V) => K_WUXrX q p.1 * KV (p.1.2.1, p.1.2.2.2, q) p.2) := by
       unfold cE
       refine sc fun q _ => ?_
       congr 1; unfold ent; rw [← Equiv.sum_comp e1.symm]; rfl
     rw [heqK, cE_pk hpQ hK_WUXrX (fun p : Q × (Wa × U × X × Xr) => (p.2.2.1, p.2.2.2.2, p.1)) hKV]
     congr 1
     · rw [cE_sub hpQ hK_WUXrX]
       congr 2
       have : (fun p : Q × Wa × U × X × Xr => pQ p.1 * K_WUXrX p.1 p.2) =
           push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) J := by
         rw [hP_QWUXrX_eq]; ext ⟨q, w, u, x, xr⟩; dsimp [K_WUXrX]; ring
       rw [this]
     · have hpush_UXrQ : push (fun p : Q × (Wa × U × X × Xr) => (p.2.2.1, p.2.2.2.2, p.1)) (fun p => pQ p.1 * K_WUXrX p.1 p.2) =
           push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J := by
         have h1 : (fun p : Q × Wa × U × X × Xr => pQ p.1 * K_WUXrX p.1 p.2) =
             push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) J := by
           rw [hP_QWUXrX_eq]; ext ⟨q, w, u, x, xr⟩; dsimp [K_WUXrX]; ring
         rw [h1, pc]; rfl
       rw [hpush_UXrQ, cE_sub (pPmf _ hJ) hKV]
       congr 2; ext ⟨uxrq, v⟩
       have h1 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J uxrq =
           push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) uxrq := by
         rw [pc]; rfl
       dsimp only; rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondY1 : cE pQ K_Y1 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) - ent pQ := by
     rw [cE_sub hpQ (cK_K (pPmf _ hJ) y0)]
     congr 2; ext ⟨q, y⟩
     have h1 : pQ q = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) q := by rw [← hPQ_eq, pc]; rfl
     dsimp only; rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondJ1 : cE pQ K_J1 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) - ent pQ := by
     rw [cE_sub hpQ (cK_K (pPmf _ hJ) _)]
     congr 2; ext ⟨q, s⟩
     have h1 : pQ q = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) q := by
       rw [← hPQ_eq, pc]; rfl
     dsimp only; rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have h_WUY := ent_sub_of_cmi_zero hci_WUY
   have h_WV := ent_sub_of_cmi_zero hci_WV_UXrXY
   have h_XYV := ent_sub_of_cmi_zero hci_XYV
   simp only [pc] at h_WUY h_WV h_XYV
   rw [hcond1, hcondY1, hcondJ1]
   dsimp only [IXXY, IVYr, IYVf]; unfold cmi; simp only [pc]
   have he_Q : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J) = ent pQ := by rw [hPQ_eq]
   have he_QY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, t.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) := epce J (eP Q Y) fun _ => rfl
   have he_UXrQV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) := epce J (eP (U × Xr × Q) V) fun _ => rfl
   have he_WUXrX : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.1, t.2.2.1), (t.2.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) J) := by
     let e : (Q × Wa × U × X × Xr) ≃ ((Wa × U) × (X × Xr × Q)) :=
       ⟨fun s => ((s.2.1, s.2.2.1), (s.2.2.2.1, s.2.2.2.2, s.1)), fun s => (s.2.2.2, (s.1.1, s.1.2, s.2.1, s.2.2.1)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_XXrQ : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, t.2.2.2.2.1, t.1)) J) := epce J (Equiv.prodAssoc X Xr Q).symm fun _ => rfl
   have he_XXrYQ : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, (t.2.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let e : (Y × X × Xr × Q) ≃ ((X × Xr) × Y × Q) :=
       ⟨fun s => ((s.2.1, s.2.2.1), (s.1, s.2.2.2)), fun s => (s.2.1, (s.1.1, s.1.2, s.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_WUXrXY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.1, t.2.2.1), t.2.2.2.2.2.1, (t.2.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let e : ((Wa × U) × Y × (X × Xr × Q)) ≃ (Wa × (U × X × Xr × Y × Q)) :=
       ⟨fun s => (s.1.1, (s.1.2, s.2.2.1, s.2.2.2.1, s.2.1, s.2.2.2.2)), fun s => ((s.1, s.2.1), (s.2.2.2.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.2))), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_WUXrXYV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) := by
     let e : (Q × (Wa × U × X × Xr × V) × Y) ≃ (Wa × V × (U × X × Xr × Y × Q)) :=
       ⟨fun s => (s.2.1.1, s.2.1.2.2.2.2, (s.2.1.2.1, s.2.1.2.2.1, s.2.1.2.2.2.1, s.2.2, s.1)), fun s => (s.2.2.2.2.2.2, ((s.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.1), s.2.2.2.2.2.1)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_UXrXYV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := rfl
   have he_UXrYrQ : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)) J) := by
     let e : (U × Xr × Yr × Q) ≃ (Yr × (U × Xr × Q)) :=
       ⟨fun s => (s.2.2.1, (s.1, s.2.1, s.2.2.2)), fun s => (s.2.1, s.2.2.1, s.1, s.2.2.2), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_UXrYrQV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) := by
     let e : (V × (U × Xr × Yr × Q)) ≃ (V × Yr × (U × Xr × Q)) :=
       ⟨fun s => (s.1, s.2.2.2.1, (s.2.1, s.2.2.1, s.2.2.2.2)), fun s => (s.1, (s.2.2.1, s.2.2.2.1, s.2.1, s.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_UXrXYYrQ : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) := by
     let e : ((X × Y) × (U × Xr × Yr × Q)) ≃ (Yr × (U × X × Xr × Y × Q)) :=
       ⟨fun s => (s.2.2.2.1, (s.2.1, s.1.1, s.2.2.1, s.1.2, s.2.2.2.2)), fun s => ((s.2.2.1, s.2.2.2.2.1), (s.2.1, s.2.2.2.1, s.1, s.2.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_UXrXYYrQV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) := by
     let e : ((X × Y) × V × (U × Xr × Yr × Q)) ≃ (Yr × V × (U × X × Xr × Y × Q)) :=
       ⟨fun s => (s.2.2.2.2.1, s.2.1, (s.2.2.1, s.1.1, s.2.2.2.1, s.1.2, s.2.2.2.2.2)), fun s => ((s.2.2.2.1, s.2.2.2.2.2.1), s.2.1, (s.2.2.1, s.2.2.2.2.1, s.1, s.2.2.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   dsimp only [Function.comp_def] at h_WUY h_WV h_XYV ⊢
   linarith
 have hcase2b : cE P2 Kc2 + cE P2 KY2 - cE P2 KJ2 = IXVY + IVYr - IYVc := by
   have hP2 : iP P2 := pPmf _ hJ
   let KX_q : (Q × U × Xr) → X → ℝ := fun s x => pX (s.2.1, s.1) x
   have hKX_q : iK KX_q := ⟨fun _ _ => hpX.1 _ _, fun _ => hpX.2 _⟩
   have hP_QUXrX : (fun p : (Q × U × Xr) × X => P2 p.1 * KX_q p.1 p.2) =
       push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J := by
     ext ⟨⟨q, u, xr⟩, x⟩
     have hL : P2 (q, u, xr) = ∑ w : Wa, pQ q * pW q w * pU (w, q) u * pXr (w, q) xr := by
       unfold P2 push J thm7Joint; simp_rw [spt]
       rw [sum_eq_single q]
       · refine sc fun w _ => ?_
         rw [sum_eq_single u]
         · have h1 : ∀ x' : X, ∑ xr' : Xr, ∑ y : Y, ∑ yr : Yr, ∑ v : V, (if (q, u, xr') = (q, u, xr) then pQ q * pW q w * pU (w, q) u * pX (u, q) x' * pXr (w, q) xr' * W (x', xr') (y, yr) * pV (u, xr', yr, q) v else 0) = pQ q * pW q w * pU (w, q) u * pX (u, q) x' * pXr (w, q) xr := by
             intro x'; rw [sum_eq_single xr]
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]
               simp_rw [← ms]
               have hW1 : ∑ y : Y, ∑ yr : Yr, W (x', xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x', xr)
               rw [hW1, mul_one]
             · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
             · exact nu
           simp_rw [h1]
           calc ∑ x' : X, pQ q * pW q w * pU (w, q) u * pX (u, q) x' * pXr (w, q) xr = (pQ q * pW q w * pU (w, q) u * pXr (w, q) xr) * ∑ x' : X, pX (u, q) x' := by rw [ms]; refine sc fun _ _ => by ring
             _ = pQ q * pW q w * pU (w, q) u * pXr (w, q) xr := by rw [hpX.2, mul_one]
         · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
         · exact nu
       · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
       · exact nu
     rw [hL]; dsimp [KX_q]; rw [sm]
     unfold push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q]
     · refine sc fun w _ => ?_
       rw [sum_eq_single u]
       · rw [sum_eq_single x]
         · rw [sum_eq_single xr]
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             simp_rw [← ms]
             have hW1 : ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x, xr)
             rw [hW1, mul_one]; ring
           · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
           · exact nu
         · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
         · exact nu
       · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   have hcond2b : cE P2 Kc2 = (ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J) - ent P2) + (ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) - ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J)) := by
     have heqK : cE P2 Kc2 = cE P2 (fun s (xv : X × V) => KX_q s xv.1 * KV (s.2.1, s.2.2, s.1) xv.2) := rfl
     rw [heqK, cE_pk hP2 hKX_q (fun p : (Q × U × Xr) × X => (p.1.2.1, p.1.2.2, p.1.1)) hKV]
     congr 1
     · rw [cE_sub hP2 hKX_q, hP_QUXrX]
     · have hpush : push (fun p : (Q × U × Xr) × X => (p.1.2.1, p.1.2.2, p.1.1)) (fun p => P2 p.1 * KX_q p.1 p.2) =
           push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J := by
         rw [hP_QUXrX, pc]; rfl
       rw [hpush, cE_sub (pPmf _ hJ) hKV]
       congr 2; ext ⟨uxrq, v⟩
       have h1 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J uxrq =
           push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) uxrq := by
         rw [pc]; rfl
       dsimp only; rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondY2b : cE P2 KY2 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) - ent P2 := by
     rw [cE_sub hP2 (cK_K (pPmf _ hJ) y0)]
     congr 2; ext ⟨quxr, y⟩
     have h1 : P2 quxr = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) quxr := by dsimp [P2]; rw [pc]; rfl
     change P2 quxr * _ = _
     rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondJ2b : cE P2 KJ2 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) - ent P2 := by
     rw [cE_sub hP2 (cK_K (pPmf _ hJ) _)]
     congr 2; ext ⟨quxr, s⟩
     have h1 : P2 quxr = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) quxr := by
       dsimp [P2]; rw [pc]; rfl
     change P2 quxr * _ = _
     rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have h_YV := ent_sub_of_cmi_zero hci_YV
   simp only [pc] at h_YV
   rw [hcond2b, hcondY2b, hcondJ2b]
   dsimp only [IXVY, IVYr, IYVc, P2]; unfold cmi; simp only [pc]
   have he1 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J) := by
     let e : (U × Xr × Q) ≃ (Q × U × Xr) :=
       ⟨fun s => (s.2.2, s.1, s.2.1), fun s => (s.2.1, s.2.2, s.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he2 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J) := by
     let e : ((Q × U × Xr) × X) ≃ (X × (U × Xr × Q)) :=
       ⟨fun s => (s.2, (s.1.2.1, s.1.2.2, s.1.1)), fun s => ((s.2.2.2, s.2.1, s.2.2.1), s.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he3 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) := epce J (eP (U × Xr × Q) V) fun _ => rfl
   have he4 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) := by
     let e : ((Q × U × Xr) × Y) ≃ (U × Xr × Y × Q) :=
       ⟨fun s => (s.1.2.1, s.1.2.2, s.2, s.1.1), fun s => ((s.2.2.2, s.1, s.2.1), s.2.2.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he5 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := by
     let e : (V × (U × Xr × Y × Q)) ≃ ((V × Y) × (U × Xr × Q)) :=
       ⟨fun s => ((s.1, s.2.2.2.1), (s.2.1, s.2.2.1, s.2.2.2.2)), fun s => (s.1.1, (s.2.1, s.2.2.1, s.1.2, s.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he6 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) := by
     let e : ((Q × U × Xr) × (X × V) × Y) ≃ (X × (V × Y) × (U × Xr × Q)) :=
       ⟨fun s => (s.2.1.1, (s.2.1.2, s.2.2), (s.1.2.1, s.1.2.2, s.1.1)), fun s => ((s.2.2.2.2, s.2.2.1, s.2.2.2.1), ((s.1, s.2.1.1), s.2.1.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he7 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)) J) := by
     let e : (U × Xr × Yr × Q) ≃ (Yr × (U × Xr × Q)) :=
       ⟨fun s => (s.2.2.1, (s.1, s.2.1, s.2.2.2)), fun s => (s.2.1, s.2.2.1, s.1, s.2.2.2), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he8 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) := by
     let e : (V × (U × Xr × Yr × Q)) ≃ (V × Yr × (U × Xr × Q)) :=
       ⟨fun s => (s.1, s.2.2.2.1, (s.2.1, s.2.2.1, s.2.2.2.2)), fun s => (s.1, (s.2.2.1, s.2.2.2.1, s.2.1, s.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he9 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) := by
     let e : (Y × (U × Xr × Yr × Q)) ≃ (Yr × (U × Xr × Y × Q)) :=
       ⟨fun s => (s.2.2.2.1, (s.2.1, s.2.2.1, s.1, s.2.2.2.2)), fun s => (s.2.2.2.1, (s.2.1, s.2.2.1, s.1, s.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he10 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J) := by
     let e : (Y × V × (U × Xr × Yr × Q)) ≃ (Yr × V × (U × Xr × Y × Q)) :=
       ⟨fun s => (s.2.2.2.2.1, s.2.1, (s.2.2.1, s.2.2.2.1, s.1, s.2.2.2.2.2)), fun s => (s.2.2.2.2.1, s.2.1, (s.2.2.1, s.2.2.2.1, s.1, s.2.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   dsimp only [Function.comp_def] at h_YV ⊢
   linarith
 have hcase3 : IXrY + IXVY + IVYr - IYVc ≤ cE Pd Kc3 + cE Pd K_Y3 - cE Pd K_J3 := by
   have hPd : iP Pd := pPmf _ hJ
   let KXr_q : (Q × Wa × U) → Xr → ℝ := fun s xr => pXr (s.2.1, s.1) xr
   have hKXr_q : iK KXr_q := ⟨fun _ _ => hpXr.1 _ _, fun _ => hpXr.2 _⟩
   have hKc2 : iK Kc2 := by
     refine ⟨fun s xv => mn (hpX.1 _ _) (hKV.1 _ _), fun s => ?_⟩
     dsimp [Kc2]; rw [spt]
     simp_rw [← ms, hKV.2, mul_one, hpX.2]
   have hP_QWUXr : (fun p : (Q × Wa × U) × Xr => Pd p.1 * KXr_q p.1 p.2) =
       push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.1)) J := by
     ext ⟨⟨q, w, u⟩, xr⟩
     have hL : Pd (q, w, u) = pQ q * pW q w * pU (w, q) u := by
       unfold Pd push J thm7Joint; simp_rw [spt]
       rw [sum_eq_single q]
       · rw [sum_eq_single w]
         · rw [sum_eq_single u]
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             simp_rw [← ms]
             have hW1 : ∀ x xr', ∑ y : Y, ∑ yr : Yr, W (x, xr') (y, yr) = 1 := fun x xr' => by simpa [spt] using hW.2 (x, xr')
             simp_rw [hW1, mul_one, ← ms, hpXr.2, mul_one, ← ms, hpX.2, mul_one]
           · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
           · exact nu
         · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
         · exact nu
       · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
       · exact nu
     rw [hL]; dsimp [KXr_q]
     unfold push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q]
     · rw [sum_eq_single w]
       · rw [sum_eq_single u]
         · have h1 : ∀ x : X, ∑ xr' : Xr, ∑ y : Y, ∑ yr : Yr, ∑ v : V, (if ((q, w, u), xr') = ((q, w, u), xr) then pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr' * W (x, xr') (y, yr) * pV (u, xr', yr, q) v else 0) = pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr := by
             intro x; rw [sum_eq_single xr]
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]
               simp_rw [← ms]
               have hW1 : ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := by simpa [spt] using hW.2 (x, xr)
               rw [hW1, mul_one]
             · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
             · exact nu
           simp_rw [h1]
           calc (pQ q * pW q w * pU (w, q) u) * pXr (w, q) xr = (pQ q * pW q w * pU (w, q) u * pXr (w, q) xr) * ∑ x : X, pX (u, q) x := by rw [hpX.2, mul_one]
             _ = ∑ x : X, pQ q * pW q w * pU (w, q) u * pX (u, q) x * pXr (w, q) xr := by rw [ms]; refine sc fun _ _ => by ring
         · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
         · exact nu
       · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   let e3 : (X × Xr × V) ≃ (Xr × (X × V)) :=
     ⟨fun s => (s.2.1, (s.1, s.2.2)), fun s => (s.2.1, s.1, s.2.2), fun _ => rfl, fun _ => rfl⟩
   have hcond3 : cE Pd Kc3 = (ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.1)) J) - ent Pd) + cE P2 Kc2 := by
     have heqK : cE Pd Kc3 = cE Pd (fun s (p : Xr × (X × V)) => KXr_q s p.1 * Kc2 (s.1, s.2.2, p.1) p.2) := by
       unfold cE
       refine sc fun s _ => ?_
       congr 1; unfold ent; rw [← Equiv.sum_comp e3.symm]
       refine sc fun p _ => ?_
       dsimp [Kc3, KXr_q, Kc2, e3]; congr 2; ring
     rw [heqK, cE_pk hPd hKXr_q (fun p : (Q × Wa × U) × Xr => (p.1.1, p.1.2.2, p.2)) hKc2]
     congr 1
     · rw [cE_sub hPd hKXr_q, hP_QWUXr]
     · have hpush : push (fun p : (Q × Wa × U) × Xr => (p.1.1, p.1.2.2, p.2)) (fun p => Pd p.1 * KXr_q p.1 p.2) = P2 := by
         rw [hP_QWUXr, pc]; rfl
       rw [hpush]
   have hcondY3 : cE Pd K_Y3 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) - ent Pd := by
     rw [cE_sub hPd (cK_K (pPmf _ hJ) y0)]
     congr 2; ext ⟨qwu, y⟩
     have h1 : Pd qwu = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) qwu := by dsimp [Pd]; rw [pc]; rfl
     dsimp only; rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondJ3 : cE Pd K_J3 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) - ent Pd := by
     rw [cE_sub hPd (cK_K (pPmf _ hJ) _)]
     congr 2; ext ⟨qwu, s⟩
     have h1 : Pd qwu = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) qwu := by
       dsimp [Pd]; rw [pc]; rfl
     dsimp only; rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondY2b : cE P2 KY2 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) - ent P2 := by
     rw [cE_sub (pPmf _ hJ) (cK_K (pPmf _ hJ) y0)]
     congr 2; ext ⟨quxr, y⟩
     have h1 : P2 quxr = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) quxr := by dsimp [P2]; rw [pc]; rfl
     change P2 quxr * _ = _
     rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hcondJ2b : cE P2 KJ2 = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) - ent P2 := by
     rw [cE_sub (pPmf _ hJ) (cK_K (pPmf _ hJ) _)]
     congr 2; ext ⟨quxr, s⟩
     have h1 : P2 quxr = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) quxr := by
       dsimp [P2]; rw [pc]; rfl
     change P2 quxr * _ = _
     rw [h1]; exact mcK (pPmf _ hJ) _ _ _
   have hnn_UXrY : 0 ≤ cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, (t.2.1, t.2.2.2.2.2.1, t.1))) J) := cmi_nn (pPmf _ hJ)
   have h_W_XYV := ent_sub_of_cmi_zero hci_W_XYV
   have h_XrU := ent_sub_of_cmi_zero hci_XrU
   have hci_WY : cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = 0 := by
     let p_all := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.2.2.2.1, (t.2.2.2.1, t.2.2.2.2.2.2.2)), (t.2.2.1, t.2.2.2.2.1, t.1))) J
     have heq : cmi p_all = 0 := by
       let eB : (X × Y × V) ≃ (Y × (X × V)) :=
         ⟨fun s => (s.2.1, (s.1, s.2.2)), fun s => (s.2.1, s.1, s.2.2), fun _ => rfl, fun _ => rfl⟩
       have h1 : p_all = push (fun t : Wa × (X × Y × V) × (U × Xr × Q) => (eR Wa t.1, eB t.2.1, eR _ t.2.2)) (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
         dsimp [p_all, eB]; rw [pc]; rfl
       rw [h1, cmi_equiv, hci_W_XYV]
     have hcr := cmi_cr p_all
     have hnn1 : 0 ≤ cmi (push (fun t : Wa × (Y × (X × V)) × (U × Xr × Q) => (t.1, t.2.1.1, t.2.2)) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
     have hnn2 : 0 ≤ cmi (push (fun t : Wa × (Y × (X × V)) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p_all) := cmi_nn (pPmf _ (pPmf _ hJ))
     have h0 : cmi (push (fun t : Wa × (Y × (X × V)) × (U × Xr × Q) => (t.1, t.2.1.1, t.2.2)) p_all) = 0 := by linarith
     have h2 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J =
         push (fun t : Wa × (Y × (X × V)) × (U × Xr × Q) => (t.1, t.2.1.1, t.2.2)) p_all := by
       dsimp [p_all]; rw [pc]; rfl
     rw [h2, h0]
   have h_WY := ent_sub_of_cmi_zero hci_WY
   simp only [pc] at h_W_XYV h_XrU h_WY
   unfold cmi at hnn_UXrY; simp only [pc] at hnn_UXrY
   have hsub : IXrY + IXVY + IVYr - IYVc = IXrY + (IXVY + IVYr - IYVc) := by ring
   rw [hsub, ← hcase2b, hcond3, hcondY3, hcondJ3, hcondY2b, hcondJ2b]
   dsimp only [IXrY, Pd, P2]; unfold cmi; simp only [pc]
   have he_QWU : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, (t.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J) := by
     let e : (Q × Wa × U) ≃ (U × (Wa × Q)) :=
       ⟨fun s => (s.2.2, (s.2.1, s.1)), fun s => (s.2.2, s.2.1, s.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWUXr : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, (t.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.1)) J) := by
     let e : ((Q × Wa × U) × Xr) ≃ (U × Xr × (Wa × Q)) :=
       ⟨fun s => (s.1.2.2, s.2, (s.1.2.1, s.1.1)), fun s => ((s.2.2.2, s.2.2.1, s.1), s.2.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWUXr2 : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.1)) J) := by
     let e : ((Q × Wa × U) × Xr) ≃ (Wa × (U × Xr × Q)) :=
       ⟨fun s => (s.1.2.1, (s.1.2.2, s.2, s.1.1)), fun s => ((s.2.2.2, s.1, s.2.1), s.2.2.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWUY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, (t.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) := by
     let e : ((Q × Wa × U) × Y) ≃ (U × (Wa × Y × Q)) :=
       ⟨fun s => (s.1.2.2, (s.1.2.1, s.2, s.1.1)), fun s => ((s.2.2.2, s.2.1, s.1), s.2.2.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWUXrY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, (t.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let e : (Wa × Y × (U × Xr × Q)) ≃ (U × Xr × (Wa × Y × Q)) :=
       ⟨fun s => (s.2.2.1, s.2.2.2.1, (s.1, s.2.1, s.2.2.2.2)), fun s => (s.2.2.1, s.2.2.2.1, (s.1, s.2.1, s.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, t.2.2.2.2.2.1, t.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, (t.2.1, t.1))) J) := by
     let e : (Y × (Wa × Q)) ≃ (Wa × Y × Q) :=
       ⟨fun s => (s.2.1, s.1, s.2.2), fun s => (s.2.1, (s.1, s.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWXrY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, (t.2.1, t.2.2.2.2.2.1, t.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) := by
     let e : (Xr × Y × (Wa × Q)) ≃ (Xr × (Wa × Y × Q)) :=
       ⟨fun s => (s.1, (s.2.2.1, s.2.1, s.2.2.2)), fun s => (s.1, s.2.2.1, (s.2.1, s.2.2.2)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QUXr : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.1, t.1)) J) := by
     let e : (U × Xr × Q) ≃ (Q × U × Xr) :=
       ⟨fun s => (s.2.2, s.1, s.2.1), fun s => (s.2.1, s.2.2, s.1), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QUXrY : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let e : (Y × (U × Xr × Q)) ≃ ((Q × U × Xr) × Y) :=
       ⟨fun s => ((s.2.2.2, s.2.1, s.2.2.1), s.1), fun s => (s.2, (s.1.2.1, s.1.2.2, s.1.1)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QUXrXYV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let e : ((X × Y × V) × (U × Xr × Q)) ≃ ((Q × U × Xr) × (X × V) × Y) :=
       ⟨fun s => ((s.2.2.2, s.2.1, s.2.2.1), ((s.1.1, s.1.2.2), s.1.2.1)), fun s => ((s.2.1.1, s.2.2, s.2.1.2), (s.1.2.1, s.1.2.2, s.1.1)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   have he_QWUXrXYV : ent (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) = ent (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
     let e : (Wa × (X × Y × V) × (U × Xr × Q)) ≃ ((Q × Wa × U) × (X × Xr × V) × Y) :=
       ⟨fun s => ((s.2.2.2.2, s.1, s.2.2.1), ((s.2.1.1, s.2.2.2.1, s.2.1.2.2), s.2.1.2.1)), fun s => (s.1.2.1, (s.2.1.1, s.2.2, s.2.1.2.2), (s.1.2.2, s.2.1.2.1, s.1.1)), fun _ => rfl, fun _ => rfl⟩
     exact epce J e fun _ => rfl
   dsimp only [Function.comp_def] at h_W_XYV h_XrU h_WY hnn_UXrY ⊢
   linarith
 exact ⟨hcase1, hcase2b, hcase3⟩
abbrev RCB (Wa U X Xr V : Type) (n M1 M2 K S : ℕ) :=
 (Fn n Wa) ×
 (Fin K → Fn n Xr) ×
 (Fin M1 → Fn n U) ×
 (Fin M1 → Fin M2 → Fn n X) ×
 (Fin K → Fin M1 → VT K S n V)
abbrev BCB (Wa U X Xr V : Type) (n M1 M2 K S : ℕ) :=
 Fin M1 → RCB Wa U X Xr V n M1 M2 K S
noncomputable instance instFintypeRowCB {Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {n M1 M2 K S : ℕ} : Fintype (RCB Wa U X Xr V n M1 M2 K S) := @instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance inferInstance)))
noncomputable def rCBp {Q Wa U X Xr V : Type} (pW : Q → Wa → ℝ) (pXr : Wa × Q → Xr → ℝ) (pU : Wa × Q → U → ℝ) (pX : U × Q → X → ℝ) (KV : U × Xr × Q → V → ℝ) {n M1 M2 K S : ℕ} (q : Fn n Q) (row : RCB Wa U X Xr V n M1 M2 K S) : ℝ := pP pW q row.1 * (∏ k : Fin K, pP pXr (fun i => (row.1 i, q i)) (row.2.1 k)) * (∏ m1' : Fin M1, pP pU (fun i => (row.1 i, q i)) (row.2.2.1 m1')) * (∏ m1' : Fin M1, ∏ m2 : Fin M2, pP pX (fun i => (row.2.2.1 m1' i, q i)) (row.2.2.2.1 m1' m2)) * (∏ k : Fin K, ∏ m1' : Fin M1, ∏ ks : Fin K × Fin S, pP KV (fun i => (row.2.2.1 m1' i, row.2.1 k i, q i)) (row.2.2.2.2 k m1' ks))
noncomputable def bCBp {Q Wa U X Xr V : Type} (pW : Q → Wa → ℝ) (pXr : Wa × Q → Xr → ℝ) (pU : Wa × Q → U → ℝ) (pX : U × Q → X → ℝ) (KV : U × Xr × Q → V → ℝ) {n M1 M2 K S : ℕ} (q : Fn n Q) (cb : BCB Wa U X Xr V n M1 M2 K S) : ℝ := ∏ m1 : Fin M1, rCBp pW pXr pU pX KV q (cb m1)
lemma rCBp_P {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) : iP (rCBp pW pXr pU pX KV (n := n) (M1 := M1) (M2 := M2) (K := K) (S := S) q) := by
 refine ⟨fun row => ?_, ?_⟩
 · unfold rCBp
   exact mn (mn (mn (mn (pP_nn hpW.1 _ _) (pn fun _ => pP_nn hpXr.1 _ _)) (pn fun _ => pP_nn hpU.1 _ _)) (pn fun _ => pn fun _ => pP_nn hpX.1 _ _)) (pn fun _ => pn fun _ => pn fun _ => pP_nn hKV.1 _ _)
 · unfold rCBp
   simp_rw [spt]
   have hV : ∀ (xr : Fin K → Fn n Xr) (u : Fin M1 → Fn n U), ∑ v : Fin K → Fin M1 → VT K S n V, ∏ k, ∏ m1', ∏ ks, pP KV (fun i => (u m1' i, xr k i, q i)) (v k m1' ks) = 1 := by
     intro xr u
     rw [← Fintype.prod_sum (fun k (vk : Fin M1 → VT K S n V) => ∏ m1', ∏ ks, pP KV (fun i => (u m1' i, xr k i, q i)) (vk m1' ks))]
     refine p1 fun k _ => ?_
     rw [← Fintype.prod_sum (fun m1' (vt : VT K S n V) => ∏ ks, pP KV (fun i => (u m1' i, xr k i, q i)) (vt ks))]
     refine p1 fun m1' _ => ?_
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (u m1' i, xr k i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   have hX : ∀ (u : Fin M1 → Fn n U), ∑ x : Fin M1 → Fin M2 → Fn n X, ∏ m1', ∏ m2, pP pX (fun i => (u m1' i, q i)) (x m1' m2) = 1 := by
     intro u
     rw [← Fintype.prod_sum (fun m1' (x1 : Fin M2 → Fn n X) => ∏ m2, pP pX (fun i => (u m1' i, q i)) (x1 m2))]
     refine p1 fun m1' _ => ?_
     rw [← Fintype.prod_sum (fun m2 x => pP pX (fun i => (u m1' i, q i)) x)]
     exact p1 fun m2 _ => pP_s1 hpX _
   have hU : ∀ (w : Fn n Wa), ∑ u : Fin M1 → Fn n U, ∏ m1', pP pU (fun i => (w i, q i)) (u m1') = 1 := by
     intro w; rw [← Fintype.prod_sum (fun _ u => pP pU (fun i => (w i, q i)) u)]
     exact p1 fun _ _ => pP_s1 hpU _
   have hXr : ∀ (w : Fn n Wa), ∑ xr : Fin K → Fn n Xr, ∏ k, pP pXr (fun i => (w i, q i)) (xr k) = 1 := by
     intro w; rw [← Fintype.prod_sum (fun _ xr => pP pXr (fun i => (w i, q i)) xr)]
     exact p1 fun _ _ => pP_s1 hpXr _
   simp_rw [← ms, hV, mul_one]
   simp_rw [← ms, hX, mul_one]
   simp_rw [← ms, hU, mul_one]
   simp_rw [← ms, hXr, mul_one]
   exact pP_s1 hpW q
lemma bCBp_P {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) : iP (bCBp pW pXr pU pX KV (n := n) (M1 := M1) (M2 := M2) (K := K) (S := S) q) := by
 have hrow := rCBp_P hpW hpXr hpU hpX hKV (n := n) (M1 := M1) (M2 := M2) (K := K) (S := S) q
 refine ⟨fun cb => pn fun _ => hrow.1 _, ?_⟩
 unfold bCBp; rw [← Fintype.prod_sum]; exact p1 fun _ _ => hrow.2
set_option maxHeartbeats 600000 in
lemma srA {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) (k0 : Fin K) (m10 : Fin M1) (m20 : Fin M2) (g : (Fn n Wa) → (Fn n Xr) → (Fn n U) → (Fn n X) → (VT K S n V) → ℝ) : ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * g row.1 (row.2.1 k0) (row.2.2.1 m10) (row.2.2.2.1 m10 m20) (row.2.2.2.2 k0 m10) = ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * g w xr u x vt := by
 unfold rCBp
 simp_rw [spt]
 refine sc fun w _ => ?_
 rw [ms]
 have hstepV : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X), ∑ vF : Fin K → Fin M1 → VT K S n V, (∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (vF k0 m10) = ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) (xF m10 m20) vt := by
   intro xrF uF xF
   have hpmf1 : ∀ k : Fin K, iP (fun v1 : Fin M1 → VT K S n V => ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (v1 m1' ks)) := by
     intro k
     refine ⟨fun _ => pn fun _ => pn fun _ => pP_nn hKV.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m1' (vt : VT K S n V) => ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vt ks))]
     refine p1 fun m1' _ => ?_
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1' i, xrF k i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   have hpmf2 : ∀ m1' : Fin M1, iP (fun vt : VT K S n V => ∏ ks, pP KV (fun i => (uF m1' i, xrF k0 i, q i)) (vt ks)) := by
     intro m1'
     refine ⟨fun _ => pn fun _ => pP_nn hKV.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1' i, xrF k0 i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   rw [sp1 hpmf1 k0 (fun v1 => g w (xrF k0) (uF m10) (xF m10 m20) (v1 m10))]
   exact sp1 hpmf2 m10 (fun vt => g w (xrF k0) (uF m10) (xF m10 m20) vt)
 have hstepX : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ xF : Fin M1 → Fin M2 → Fn n X, (∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) (xF m10 m20) vt = ∑ x, pP pX (fun i => (uF m10 i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) x vt := by
   intro xrF uF
   have hpmf1 : ∀ m1' : Fin M1, iP (fun x1 : Fin M2 → Fn n X => ∏ m2, pP pX (fun i => (uF m1' i, q i)) (x1 m2)) := by
     intro m1'; refine ⟨fun _ => pn fun _ => pP_nn hpX.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m2 x => pP pX (fun i => (uF m1' i, q i)) x)]
     exact p1 fun m2 _ => pP_s1 hpX _
   have hpmf2 : ∀ m2 : Fin M2, iP (pP pX (fun i => (uF m10 i, q i))) := fun _ => ⟨pP_nn hpX.1 _, pP_s1 hpX _⟩
   rw [sp1 hpmf1 m10 (fun x1 => ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) (x1 m20) vt)]
   exact sp1 hpmf2 m20 (fun x => ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) x vt)
 have hstepU : ∀ (xrF : Fin K → Fn n Xr), ∑ uF : Fin M1 → Fn n U, (∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * ∑ x, pP pX (fun i => (uF m10 i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) x vt = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) u x vt := by
   intro xrF
   exact sp1 (fun _ => ⟨pP_nn hpU.1 _, pP_s1 hpU _⟩) m10 (fun u => ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) u x vt)
 have hstepXr : ∑ xrF : Fin K → Fn n Xr, (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) u x vt = ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * g w xr u x vt := sp1 (fun _ => ⟨pP_nn hpXr.1 _, pP_s1 hpXr _⟩) k0 (fun xr => ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * g w xr u x vt)
 rw [← ms]
 have hrearr : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X) (vF : Fin K → Fin M1 → VT K S n V), pP pW q w * (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * (∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * (∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * (∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (vF k0 m10) = pP pW q w * ((∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ((∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * ((∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * ((∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (vF k0 m10))))) := fun _ _ _ _ => by ring
 simp_rw [hrearr, ← ms]
 congr 1; rw [← hstepXr]
 refine sc fun xrF _ => ?_; congr 1; rw [← hstepU]
 refine sc fun uF _ => ?_; congr 1; rw [← hstepX]
 refine sc fun xF _ => ?_; congr 1
 exact hstepV xrF uF xF
set_option maxHeartbeats 600000 in
lemma sr2U {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) (k0 : Fin K) {m10 m1' : Fin M1} (hne : m10 ≠ m1') (m20 : Fin M2) (g : (Fn n Wa) → (Fn n Xr) → (Fn n U) → (Fn n U) → (Fn n X) → ℝ) : ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * g row.1 (row.2.1 k0) (row.2.2.1 m10) (row.2.2.1 m1') (row.2.2.2.1 m10 m20) = ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * g w xr u u' x := by
 unfold rCBp; simp_rw [spt]
 refine sc fun w _ => ?_
 rw [ms]
 have hV : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ vF : Fin K → Fin M1 → VT K S n V, ∏ k, ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vF k m1 ks) = 1 := by
   intro xrF uF
   rw [← Fintype.prod_sum (fun k (vk : Fin M1 → VT K S n V) => ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vk m1 ks))]
   refine p1 fun k _ => ?_
   rw [← Fintype.prod_sum (fun m1 (vt : VT K S n V) => ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vt ks))]
   refine p1 fun m1 _ => ?_
   rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1 i, xrF k i, q i)) v)]
   exact p1 fun ks _ => pP_s1 hKV _
 have hX : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ xF : Fin M1 → Fin M2 → Fn n X, (∏ m1, ∏ m2, pP pX (fun i => (uF m1 i, q i)) (xF m1 m2)) * g w (xrF k0) (uF m10) (uF m1') (xF m10 m20) = ∑ x, pP pX (fun i => (uF m10 i, q i)) x * g w (xrF k0) (uF m10) (uF m1') x := by
   intro xrF uF
   have hpmf1 : ∀ m1 : Fin M1, iP (fun x1 : Fin M2 → Fn n X => ∏ m2, pP pX (fun i => (uF m1 i, q i)) (x1 m2)) := by
     intro m1; refine ⟨fun _ => pn fun _ => pP_nn hpX.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m2 x => pP pX (fun i => (uF m1 i, q i)) x)]
     exact p1 fun m2 _ => pP_s1 hpX _
   rw [sp1 hpmf1 m10 (fun x1 => g w (xrF k0) (uF m10) (uF m1') (x1 m20))]
   exact sp1 (fun _ => ⟨pP_nn hpX.1 _, pP_s1 hpX _⟩) m20 (fun x => g w (xrF k0) (uF m10) (uF m1') x)
 have hU : ∀ (xrF : Fin K → Fn n Xr), ∑ uF : Fin M1 → Fn n U, (∏ m1, pP pU (fun i => (w i, q i)) (uF m1)) * ∑ x, pP pX (fun i => (uF m10 i, q i)) x * g w (xrF k0) (uF m10) (uF m1') x = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * g w (xrF k0) u u' x := by
   intro xrF
   exact sp2 (fun _ => ⟨pP_nn hpU.1 _, pP_s1 hpU _⟩) hne (fun u u' => ∑ x, pP pX (fun i => (u i, q i)) x * g w (xrF k0) u u' x)
 have hXr : ∑ xrF : Fin K → Fn n Xr, (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * g w (xrF k0) u u' x = ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * g w xr u u' x := sp1 (fun _ => ⟨pP_nn hpXr.1 _, pP_s1 hpXr _⟩) k0 (fun xr => ∑ u, pP pU (fun i => (w i, q i)) u * ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * g w xr u u' x)
 rw [← ms]
 have hrearr : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X) (vF : Fin K → Fin M1 → VT K S n V), pP pW q w * (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * (∏ m1, pP pU (fun i => (w i, q i)) (uF m1)) * (∏ m1, ∏ m2, pP pX (fun i => (uF m1 i, q i)) (xF m1 m2)) * (∏ k, ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vF k m1 ks)) * g w (xrF k0) (uF m10) (uF m1') (xF m10 m20) = pP pW q w * ((∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ((∏ m1, pP pU (fun i => (w i, q i)) (uF m1)) * ((∏ m1, ∏ m2, pP pX (fun i => (uF m1 i, q i)) (xF m1 m2)) * (g w (xrF k0) (uF m10) (uF m1') (xF m10 m20) * (∏ k, ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vF k m1 ks)))))) := fun _ _ _ _ => by ring
 simp_rw [hrearr, ← ms]
 congr 1; rw [← hXr]
 refine sc fun xrF _ => ?_; congr 1; rw [← hU]
 refine sc fun uF _ => ?_; congr 1; rw [← hX]
 refine sc fun xF _ => ?_
 rw [hV xrF uF, mul_one]
set_option maxHeartbeats 600000 in
lemma sr2Xr {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) {k0 k' : Fin K} (hne : k0 ≠ k') (m10 : Fin M1) (m20 : Fin M2) (g : (Fn n Wa) → (Fn n Xr) → (Fn n Xr) → (Fn n U) → (Fn n X) → ℝ) : ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * g row.1 (row.2.1 k0) (row.2.1 k') (row.2.2.1 m10) (row.2.2.2.1 m10 m20) = ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * g w xr xr' u x := by
 unfold rCBp; simp_rw [spt]
 refine sc fun w _ => ?_
 rw [ms]
 have hV : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ vF : Fin K → Fin M1 → VT K S n V, ∏ k, ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vF k m1 ks) = 1 := by
   intro xrF uF
   rw [← Fintype.prod_sum (fun k (vk : Fin M1 → VT K S n V) => ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vk m1 ks))]
   refine p1 fun k _ => ?_
   rw [← Fintype.prod_sum (fun m1 (vt : VT K S n V) => ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vt ks))]
   refine p1 fun m1 _ => ?_
   rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1 i, xrF k i, q i)) v)]
   exact p1 fun ks _ => pP_s1 hKV _
 have hX : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ xF : Fin M1 → Fin M2 → Fn n X, (∏ m1, ∏ m2, pP pX (fun i => (uF m1 i, q i)) (xF m1 m2)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) = ∑ x, pP pX (fun i => (uF m10 i, q i)) x * g w (xrF k0) (xrF k') (uF m10) x := by
   intro xrF uF
   have hpmf1 : ∀ m1 : Fin M1, iP (fun x1 : Fin M2 → Fn n X => ∏ m2, pP pX (fun i => (uF m1 i, q i)) (x1 m2)) := by
     intro m1; refine ⟨fun _ => pn fun _ => pP_nn hpX.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m2 x => pP pX (fun i => (uF m1 i, q i)) x)]
     exact p1 fun m2 _ => pP_s1 hpX _
   rw [sp1 hpmf1 m10 (fun x1 => g w (xrF k0) (xrF k') (uF m10) (x1 m20))]
   exact sp1 (fun _ => ⟨pP_nn hpX.1 _, pP_s1 hpX _⟩) m20 (fun x => g w (xrF k0) (xrF k') (uF m10) x)
 have hU : ∀ (xrF : Fin K → Fn n Xr), ∑ uF : Fin M1 → Fn n U, (∏ m1, pP pU (fun i => (w i, q i)) (uF m1)) * ∑ x, pP pX (fun i => (uF m10 i, q i)) x * g w (xrF k0) (xrF k') (uF m10) x = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * g w (xrF k0) (xrF k') u x := by
   intro xrF
   exact sp1 (fun _ => ⟨pP_nn hpU.1 _, pP_s1 hpU _⟩) m10 (fun u => ∑ x, pP pX (fun i => (u i, q i)) x * g w (xrF k0) (xrF k') u x)
 have hXr : ∑ xrF : Fin K → Fn n Xr, (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * g w (xrF k0) (xrF k') u x = ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * g w xr xr' u x := sp2 (fun _ => ⟨pP_nn hpXr.1 _, pP_s1 hpXr _⟩) hne (fun xr xr' => ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * g w xr xr' u x)
 rw [← ms]
 have hrearr : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X) (vF : Fin K → Fin M1 → VT K S n V), pP pW q w * (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * (∏ m1, pP pU (fun i => (w i, q i)) (uF m1)) * (∏ m1, ∏ m2, pP pX (fun i => (uF m1 i, q i)) (xF m1 m2)) * (∏ k, ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vF k m1 ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) = pP pW q w * ((∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ((∏ m1, pP pU (fun i => (w i, q i)) (uF m1)) * ((∏ m1, ∏ m2, pP pX (fun i => (uF m1 i, q i)) (xF m1 m2)) * (g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) * (∏ k, ∏ m1, ∏ ks, pP KV (fun i => (uF m1 i, xrF k i, q i)) (vF k m1 ks)))))) := fun _ _ _ _ => by ring
 simp_rw [hrearr, ← ms]
 congr 1; rw [← hXr]
 refine sc fun xrF _ => ?_; congr 1; rw [← hU]
 refine sc fun uF _ => ?_; congr 1; rw [← hX]
 refine sc fun xF _ => ?_
 rw [hV xrF uF, mul_one]
set_option maxHeartbeats 600000 in
lemma sr2X {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) (k0 : Fin K) (m10 : Fin M1) {m20 m2' : Fin M2} (hne : m20 ≠ m2') (g : (Fn n Wa) → (Fn n Xr) → (Fn n U) → (Fn n X) → (Fn n X) → (VT K S n V) → ℝ) : ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * g row.1 (row.2.1 k0) (row.2.2.1 m10) (row.2.2.2.1 m10 m20) (row.2.2.2.1 m10 m2') (row.2.2.2.2 k0 m10) = ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * g w xr u x x' vt := by
 unfold rCBp; simp_rw [spt]
 refine sc fun w _ => ?_
 rw [ms]
 have hstepV : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X), ∑ vF : Fin K → Fin M1 → VT K S n V, (∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') (vF k0 m10) = ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') vt := by
   intro xrF uF xF
   have hpmf1 : ∀ k : Fin K, iP (fun v1 : Fin M1 → VT K S n V => ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (v1 m1' ks)) := by
     intro k; refine ⟨fun _ => pn fun _ => pn fun _ => pP_nn hKV.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m1' (vt : VT K S n V) => ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vt ks))]
     refine p1 fun m1' _ => ?_
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1' i, xrF k i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   have hpmf2 : ∀ m1' : Fin M1, iP (fun vt : VT K S n V => ∏ ks, pP KV (fun i => (uF m1' i, xrF k0 i, q i)) (vt ks)) := by
     intro m1'; refine ⟨fun _ => pn fun _ => pP_nn hKV.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1' i, xrF k0 i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   rw [sp1 hpmf1 k0 (fun v1 => g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') (v1 m10))]
   exact sp1 hpmf2 m10 (fun vt => g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') vt)
 have hstepX : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ xF : Fin M1 → Fin M2 → Fn n X, (∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') vt = ∑ x, pP pX (fun i => (uF m10 i, q i)) x * ∑ x', pP pX (fun i => (uF m10 i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) x x' vt := by
   intro xrF uF
   have hpmf1 : ∀ m1' : Fin M1, iP (fun x1 : Fin M2 → Fn n X => ∏ m2, pP pX (fun i => (uF m1' i, q i)) (x1 m2)) := by
     intro m1'; refine ⟨fun _ => pn fun _ => pP_nn hpX.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m2 x => pP pX (fun i => (uF m1' i, q i)) x)]
     exact p1 fun m2 _ => pP_s1 hpX _
   rw [sp1 hpmf1 m10 (fun x1 => ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) (x1 m20) (x1 m2') vt)]
   exact sp2 (fun _ => ⟨pP_nn hpX.1 _, pP_s1 hpX _⟩) hne (fun x x' => ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) x x' vt)
 have hstepU : ∀ (xrF : Fin K → Fn n Xr), ∑ uF : Fin M1 → Fn n U, (∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * ∑ x, pP pX (fun i => (uF m10 i, q i)) x * ∑ x', pP pX (fun i => (uF m10 i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) (uF m10) x x' vt = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) u x x' vt := by
   intro xrF; exact sp1 (fun _ => ⟨pP_nn hpU.1 _, pP_s1 hpU _⟩) m10 (fun u => ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) u x x' vt)
 have hstepXr : ∑ xrF : Fin K → Fn n Xr, (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * g w (xrF k0) u x x' vt = ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * g w xr u x x' vt := sp1 (fun _ => ⟨pP_nn hpXr.1 _, pP_s1 hpXr _⟩) k0 (fun xr => ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * g w xr u x x' vt)
 rw [← ms]
 have hrearr : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X) (vF : Fin K → Fin M1 → VT K S n V), pP pW q w * (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * (∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * (∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * (∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') (vF k0 m10) = pP pW q w * ((∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ((∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * ((∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * ((∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (uF m10) (xF m10 m20) (xF m10 m2') (vF k0 m10))))) := fun _ _ _ _ => by ring
 simp_rw [hrearr, ← ms]
 congr 1; rw [← hstepXr]
 refine sc fun xrF _ => ?_; congr 1; rw [← hstepU]
 refine sc fun uF _ => ?_; congr 1; rw [← hstepX]
 refine sc fun xF _ => ?_; congr 1
 exact hstepV xrF uF xF
set_option maxHeartbeats 600000 in
lemma srOX {Q Wa U X Xr V : Type} [Fintype Wa] [Fintype U] [Fintype X] [Fintype Xr] [Fintype V] {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {KV : U × Xr × Q → V → ℝ} (hKV : iK KV) {n M1 M2 K S : ℕ} (q : Fn n Q) {k0 k' : Fin K} (hkne : k0 ≠ k') (m10 : Fin M1) {m20 m2' : Fin M2} (hmne : m20 ≠ m2') (g : (Fn n Wa) → (Fn n Xr) → (Fn n Xr) → (Fn n U) → (Fn n X) → (Fn n X) → (VT K S n V) → (VT K S n V) → ℝ) : ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * g row.1 (row.2.1 k0) (row.2.1 k') (row.2.2.1 m10) (row.2.2.2.1 m10 m20) (row.2.2.2.1 m10 m2') (row.2.2.2.2 k0 m10) (row.2.2.2.2 k' m10) = ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * g w xr xr' u x x' vt vt' := by
 unfold rCBp; simp_rw [spt]
 refine sc fun w _ => ?_
 rw [ms]
 have hstepV : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X), ∑ vF : Fin K → Fin M1 → VT K S n V, (∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (vF k0 m10) (vF k' m10) = ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') vt vt' := by
   intro xrF uF xF
   have hpmf1 : ∀ k : Fin K, iP (fun v1 : Fin M1 → VT K S n V => ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (v1 m1' ks)) := by
     intro k; refine ⟨fun _ => pn fun _ => pn fun _ => pP_nn hKV.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m1' (vt : VT K S n V) => ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vt ks))]
     refine p1 fun m1' _ => ?_
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1' i, xrF k i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   have hpmf2 : ∀ (k : Fin K) (m1' : Fin M1), iP (fun vt : VT K S n V => ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vt ks)) := by
     intro k m1'; refine ⟨fun _ => pn fun _ => pP_nn hKV.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (uF m1' i, xrF k i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   rw [sp2 hpmf1 hkne (fun v1 v2 => g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (v1 m10) (v2 m10))]
   have h2 : ∀ v1 : Fin M1 → VT K S n V, ∑ v2 : Fin M1 → VT K S n V, (∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k' i, q i)) (v2 m1' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (v1 m10) (v2 m10) = ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (v1 m10) vt' := fun v1 => sp1 (hpmf2 k') m10 (fun vt' => g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (v1 m10) vt')
   simp_rw [h2]
   exact sp1 (hpmf2 k0) m10 (fun vt => ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') vt vt')
 have hstepX : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U), ∑ xF : Fin M1 → Fin M2 → Fn n X, (∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') vt vt' = ∑ x, pP pX (fun i => (uF m10 i, q i)) x * ∑ x', pP pX (fun i => (uF m10 i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) x x' vt vt' := by
   intro xrF uF
   have hpmf1 : ∀ m1' : Fin M1, iP (fun x1 : Fin M2 → Fn n X => ∏ m2, pP pX (fun i => (uF m1' i, q i)) (x1 m2)) := by
     intro m1'; refine ⟨fun _ => pn fun _ => pP_nn hpX.1 _ _, ?_⟩
     rw [← Fintype.prod_sum (fun m2 x => pP pX (fun i => (uF m1' i, q i)) x)]
     exact p1 fun m2 _ => pP_s1 hpX _
   rw [sp1 hpmf1 m10 (fun x1 => ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) (x1 m20) (x1 m2') vt vt')]
   exact sp2 (fun _ => ⟨pP_nn hpX.1 _, pP_s1 hpX _⟩) hmne (fun x x' => ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) x x' vt vt')
 have hstepU : ∀ (xrF : Fin K → Fn n Xr), ∑ uF : Fin M1 → Fn n U, (∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * ∑ x, pP pX (fun i => (uF m10 i, q i)) x * ∑ x', pP pX (fun i => (uF m10 i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (uF m10 i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (uF m10 i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') (uF m10) x x' vt vt' = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (u i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') u x x' vt vt' := by
   intro xrF; exact sp1 (fun _ => ⟨pP_nn hpU.1 _, pP_s1 hpU _⟩) m10 (fun u => ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (u i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') u x x' vt vt')
 have hstepXr : ∑ xrF : Fin K → Fn n Xr, (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xrF k0 i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (u i, xrF k' i, q i)) (vt' ks)) * g w (xrF k0) (xrF k') u x x' vt vt' = ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * g w xr xr' u x x' vt vt' := sp2 (fun _ => ⟨pP_nn hpXr.1 _, pP_s1 hpXr _⟩) hkne (fun xr xr' => ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ vt', (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * g w xr xr' u x x' vt vt')
 rw [← ms]
 have hrearr : ∀ (xrF : Fin K → Fn n Xr) (uF : Fin M1 → Fn n U) (xF : Fin M1 → Fin M2 → Fn n X) (vF : Fin K → Fin M1 → VT K S n V), pP pW q w * (∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * (∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * (∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * (∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (vF k0 m10) (vF k' m10) = pP pW q w * ((∏ k, pP pXr (fun i => (w i, q i)) (xrF k)) * ((∏ m1', pP pU (fun i => (w i, q i)) (uF m1')) * ((∏ m1', ∏ m2, pP pX (fun i => (uF m1' i, q i)) (xF m1' m2)) * ((∏ k, ∏ m1', ∏ ks, pP KV (fun i => (uF m1' i, xrF k i, q i)) (vF k m1' ks)) * g w (xrF k0) (xrF k') (uF m10) (xF m10 m20) (xF m10 m2') (vF k0 m10) (vF k' m10))))) := fun _ _ _ _ => by ring
 simp_rw [hrearr, ← ms]
 congr 1; rw [← hstepXr]
 refine sc fun xrF _ => ?_; congr 1; rw [← hstepU]
 refine sc fun uF _ => ?_; congr 1; rw [← hstepX]
 refine sc fun xF _ => ?_; congr 1
 exact hstepV xrF uF xF
lemma en_2r {A c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, A * (2 : ℝ) ^ (-(n : ℝ) * c) ≤ ε := by
 by_cases hA : A ≤ 0
 · refine ⟨0, fun n _ => ?_⟩
   have h1 : A * (2 : ℝ) ^ (-(n : ℝ) * c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (rp2p _).le
   linarith
 · push Not at hA
   have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
   obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (A / ε) / (c * Real.log 2))
   refine ⟨N, fun n hn => ?_⟩
   have hn_gt : Real.log (A / ε) / (c * Real.log 2) < (n : ℝ) := lll hN (by exact_mod_cast hn)
   have h1 : Real.log (A / ε) < (n : ℝ) * c * Real.log 2 := by
     have := (div_lt_iff₀ (mul_pos hc hlog2)).mp hn_gt
     linarith
   have h2 := Real.exp_lt_exp.mpr h1
   rw [Real.exp_log (div_pos hA hε)] at h2
   have h3 : Real.exp ((n : ℝ) * c * Real.log 2) = (2 : ℝ) ^ ((n : ℝ) * c) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
   rw [h3] at h2
   have hinv : (2 : ℝ) ^ (-(n : ℝ) * c) = ((2 : ℝ) ^ ((n : ℝ) * c))⁻¹ := by rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
   rw [div_lt_iff₀ hε] at h2
   rw [hinv]
   have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * c) := rp2p _
   have hmul := mr h2.le (inv_pos.mpr hpos).le
   have hsimp : (2 : ℝ) ^ ((n : ℝ) * c) * ε * ((2 : ℝ) ^ ((n : ℝ) * c))⁻¹ = ε := by field_simp [hpos.ne']
   linarith
lemma en_e2r {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, Real.exp (-(1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * c)) ≤ ε := by
 obtain ⟨N, hN⟩ := en_2r (A := 1) hc (show (0 : ℝ) < 1 / (2 * max 1 (|Real.log ε| + 1)) by positivity)
 refine ⟨N, fun n hn => ?_⟩
 have h1 := hN n hn
 rw [one_mul] at h1
 have hinv : (2 : ℝ) ^ (-(n : ℝ) * c) = ((2 : ℝ) ^ ((n : ℝ) * c))⁻¹ := by rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
 rw [hinv, one_div] at h1
 have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * c) := rp2p _
 have hden : 0 < 2 * max 1 (|Real.log ε| + 1) := by positivity
 have hge : 2 * max 1 (|Real.log ε| + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * c) := (inv_le_inv₀ hpos hden).mp h1
 have hle : -(1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * c) ≤ Real.log ε := by
   have hmax : |Real.log ε| + 1 ≤ max 1 (|Real.log ε| + 1) := le_max_right _ _
   have habs : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
   linarith
 exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hε)
lemma st_pu {Q α β : Type*} [Fintype Q] [Fintype α] [Fintype β] {pQ : Q → ℝ} (hpQ : ∀ q, 0 ≤ pQ q) {K_A : Q → α → ℝ} (hKA : iK K_A) {K_joint : Q → α × β → ℝ} (hKj : iK K_joint) {K_B : Q → β → ℝ} (hKB : ∀ q b, K_B q b = ∑ a : α, K_joint q (a, b)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) {b : Fin n → β} (hb : STyp (fun p : Q × β => pQ p.1 * K_B p.1 p.2) δ (fun i => (q i, b i))) {cA : ℝ} (hA_upper : ∀ a : Fin n → α, STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, (a i, b i))) → pP K_A q a ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cA)) : ∑ a : Fin n → α, (if STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, (a i, b i))) then pP K_A q a else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cA + (1 - δ) * cE pQ K_B - (1 + δ) * cE pQ K_joint)) := by
 have h2pos : (0 : ℝ) < 2 := by norm_num
 have hKB_k : iK K_B := ⟨fun q b => by rw [hKB]; exact sum_nonneg fun a _ => hKj.1 q (a, b), fun q => by simp_rw [hKB]; rw [scc]; simpa [spt] using hKj.2 q⟩
 have htm : ∀ a : Fin n → α, (if STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, (a i, b i))) then pP K_A q a else 0) ≤ (2 : ℝ) ^ ((n : ℝ) * ((1 + δ) * cE pQ K_joint - (1 - δ) * cA)) * pP K_joint q (fun i => (a i, b i)) := by
   intro a
   by_cases h : STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, (a i, b i)))
   · simp only [h, ite_true]
     have h1 := hA_upper a h
     have h2 := (st_pb hpQ hKj hn hδ h).1
     have hmul := ml h2 (Real.rpow_pos_of_pos h2pos ((n : ℝ) * ((1 + δ) * cE pQ K_joint - (1 - δ) * cA))).le
     rw [← Real.rpow_add h2pos] at hmul
     have hexp : (n : ℝ) * ((1 + δ) * cE pQ K_joint - (1 - δ) * cA) + -(n : ℝ) * (1 + δ) * cE pQ K_joint = -(n : ℝ) * (1 - δ) * cA := by ring
     rw [hexp] at hmul
     exact h1.trans hmul
   · simp only [h, ite_false]
     exact mn (Real.rpow_pos_of_pos h2pos _).le (pP_nn hKj.1 q _)
 calc ∑ a : Fin n → α, (if STyp (fun p : Q × α × β => pQ p.1 * K_joint p.1 p.2) δ (fun i => (q i, (a i, b i))) then pP K_A q a else 0) ≤ ∑ a : Fin n → α, (2 : ℝ) ^ ((n : ℝ) * ((1 + δ) * cE pQ K_joint - (1 - δ) * cA)) * pP K_joint q (fun i => (a i, b i)) := sl fun a _ => htm a
   _ = (2 : ℝ) ^ ((n : ℝ) * ((1 + δ) * cE pQ K_joint - (1 - δ) * cA)) * pP K_B q b := by
       rw [← ms]; congr 1; unfold pP; simp_rw [hKB]
       exact (Fintype.prod_sum (fun i a => K_joint (q i) (a, b i))).symm
   _ ≤ (2 : ℝ) ^ ((n : ℝ) * ((1 + δ) * cE pQ K_joint - (1 - δ) * cA)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE pQ K_B) := ml (st_pb hpQ hKB_k hn hδ hb).2 (Real.rpow_pos_of_pos h2pos _).le
   _ = (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cA + (1 - δ) * cE pQ K_B - (1 + δ) * cE pQ K_joint)) := by rw [← Real.rpow_add h2pos]; congr 1; ring
lemma cu_eq {α : Type*} (P : α → Prop) (a0 d : α) (h0 : P a0) (huniq : ∀ a, a ≠ a0 → ¬ P a) : (if h : ∃! a, P a then Classical.choose h else d) = a0 := by
 have hex : ∃! a, P a := ⟨a0, h0, fun a ha => by by_contra hne; exact huniq a hne ha⟩
 rw [dif_pos hex]
 have hspec := Classical.choose_spec hex
 exact hspec.2 a0 h0 |>.symm
noncomputable def pF {K S : ℕ} (T : Fin K × Fin S → Prop) (d : Fin K × Fin S) : Fin K × Fin S :=
 let ord (ks : Fin K × Fin S) : ℕ := (finProdFinEquiv ks).1
 if h : ∃ ks : Fin K × Fin S, T ks ∧ ∀ ks' : Fin K × Fin S, ord ks' < ord ks → ¬ T ks'
 then Classical.choose h else d
lemma pF_s {K S : ℕ} (T : Fin K × Fin S → Prop) (d : Fin K × Fin S) (hex : ∃ ks : Fin K × Fin S, T ks) :
   let ord (ks : Fin K × Fin S) : ℕ := (finProdFinEquiv ks).1
   T (pF T d) ∧ ∀ ks' : Fin K × Fin S, ord ks' < ord (pF T d) → ¬ T ks' := by
 intro ord
 have hne : (univ.filter (fun ks : Fin K × Fin S => T ks)).Nonempty := by obtain ⟨ks, hks⟩ := hex; exact ⟨ks, Finset.mem_filter.mpr ⟨mem_univ _, hks⟩⟩
 obtain ⟨ks0, hks0_mem, hks0_min⟩ := (univ.filter (fun ks : Fin K × Fin S => T ks)).exists_min_image ord hne
 have hfirst : ∃ ks : Fin K × Fin S, T ks ∧ ∀ ks' : Fin K × Fin S, ord ks' < ord ks → ¬ T ks' := by
   refine ⟨ks0, (Finset.mem_filter.mp hks0_mem).2, fun ks' hlt hT' => ?_⟩
   have hle := hks0_min ks' (Finset.mem_filter.mpr ⟨mem_univ _, hT'⟩)
   omega
 unfold pF
 rw [dif_pos hfirst]
 exact Classical.choose_spec hfirst
lemma cE_ip {Q α β : Type*} [Fintype Q] [Fintype α] [Fintype β] {pQ : Q → ℝ} (hpQ : iP pQ) {K1 : Q → α → ℝ} (hK1 : iK K1) {K2 : Q → β → ℝ} (hK2 : iK K2) : cE pQ (fun q (p : α × β) => K1 q p.1 * K2 q p.2) = cE pQ K1 + cE pQ K2 := by
 have h := cE_pk hpQ hK1 (fun p : Q × α => p.1) hK2
 dsimp only at h
 have hpush : push (fun p : Q × α => p.1) (fun p : Q × α => pQ p.1 * K1 p.1 p.2) = pQ := by
   ext q0; unfold push; rw [spt, sum_eq_single q0]
   · simp [← ms, hK1.2]
   · intro q' _ hq'; exact sz0 fun _ => by simp [hq']
   · exact nu
 rw [hpush] at h
 exact h
lemma pPK2b {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (u : Fn n U) (xr : Fn n Xr) (x : Fn n X) (v : Fn n V) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let Kc2 : (Q × U × Xr) → (X × V) → ℝ := fun s xv => pX (s.2.1, s.1) xv.1 * KV (s.2.1, s.2.2, s.1) xv.2
   let KJ2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, v0), y0)
   STyp (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) δ (fun i => ((q i, u i, xr i), ((x i, v i), y i))) →
   pP Kc2 (fun i => (q i, u i, xr i)) (fun i => (x i, v i)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE P2 Kc2) := by
 intro J KV P2 Kc2 KJ2 hst
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hP2 : iP P2 := pPmf _ hJ
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 let KX : (Q × U × Xr) → X → ℝ := fun s a => pX (s.2.1, s.1) a
 let KV' : (Q × U × Xr) → V → ℝ := fun s b => KV (s.2.1, s.2.2, s.1) b
 have hKX : iK KX := ⟨fun _ _ => hpX.1 _ _, fun _ => hpX.2 _⟩
 have hKV' : iK KV' := ⟨fun _ _ => hKV.1 _ _, fun _ => hKV.2 _⟩
 have hJ2b_eq : (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨quxr, s⟩
   have h1 : P2 quxr = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) quxr := by
     dsimp [P2]; rw [pc]; rfl
   change P2 quxr * _ = _
   rw [h1]; exact mcK (pPmf _ hJ) _ _ _
 have hstX : STyp (fun p : (Q × U × Xr) × X => P2 p.1 * KX p.1 p.2) δ (fun i => ((q i, u i, xr i), x i)) := by
   have hpush := styp_push (fun p : (Q × U × Xr) × (X × V) × Y => (p.1, p.2.1.1)) hst
   have heq : push (fun p : (Q × U × Xr) × (X × V) × Y => (p.1, p.2.1.1)) (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) = (fun p : (Q × U × Xr) × X => P2 p.1 * KX p.1 p.2) := by
     rw [hJ2b_eq, pc]; ext ⟨⟨q0, u0, xr0⟩, x'⟩
     have hL : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J ((q0, u0, xr0), x') = (∑ w : Wa, pQ q0 * pW q0 w * pU (w, q0) u0 * pXr (w, q0) xr0) * pX (u0, q0) x' := by
       unfold push J thm7Joint; simp_rw [spt]
       rw [sum_eq_single q0]
       · rw [sm]
         refine sc fun w _ => ?_
         rw [sum_eq_single u0]
         · rw [sum_eq_single x']
           · rw [sum_eq_single xr0]
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]
               have hW1 : ∑ y : Y, ∑ yr : Yr, W (x', xr0) (y, yr) = 1 := by simpa [spt] using hW.2 (x', xr0)
               simp_rw [← ms]; rw [hW1, mul_one]; ring
             · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
             · exact nu
           · intro x'' _ hx''; exact sz4 fun _ _ _ _ =>by simp [hx'']
           · exact nu
         · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
         · exact nu
       · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
       · exact nu
     have hR : P2 (q0, u0, xr0) = ∑ w : Wa, pQ q0 * pW q0 w * pU (w, q0) u0 * pXr (w, q0) xr0 := by
       unfold P2 push J thm7Joint; simp_rw [spt]
       rw [sum_eq_single q0]
       · refine sc fun w _ => ?_
         rw [sum_eq_single u0]
         · have h1 : ∀ x'' : X, ∑ xr' : Xr, ∑ y : Y, ∑ yr : Yr, ∑ v' : V, (if (q0, u0, xr') = (q0, u0, xr0) then pQ q0 * pW q0 w * pU (w, q0) u0 * pX (u0, q0) x'' * pXr (w, q0) xr' * W (x'', xr') (y, yr) * pV (u0, xr', yr, q0) v' else 0) = pQ q0 * pW q0 w * pU (w, q0) u0 * pX (u0, q0) x'' * pXr (w, q0) xr0 := by
             intro x''; rw [sum_eq_single xr0]
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]
               have hW1 : ∑ y : Y, ∑ yr : Yr, W (x'', xr0) (y, yr) = 1 := by simpa [spt] using hW.2 (x'', xr0)
               simp_rw [← ms]; rw [hW1, mul_one]
             · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
             · exact nu
           simp_rw [h1]
           calc ∑ x'' : X, pQ q0 * pW q0 w * pU (w, q0) u0 * pX (u0, q0) x'' * pXr (w, q0) xr0 = (pQ q0 * pW q0 w * pU (w, q0) u0 * pXr (w, q0) xr0) * ∑ x'' : X, pX (u0, q0) x'' := by rw [ms]; refine sc fun _ _ => by ring
             _ = pQ q0 * pW q0 w * pU (w, q0) u0 * pXr (w, q0) xr0 := by rw [hpX.2, mul_one]
         · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
         · exact nu
       · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
       · exact nu
     dsimp only [Function.comp_def, KX]; rw [hL, hR]
   rw [heq] at hpush; exact hpush
 have hstV : STyp (fun p : (Q × U × Xr) × V => P2 p.1 * KV' p.1 p.2) δ (fun i => ((q i, u i, xr i), v i)) := by
   have hpush := styp_push (fun p : (Q × U × Xr) × (X × V) × Y => (p.1, p.2.1.2)) hst
   have heq : push (fun p : (Q × U × Xr) × (X × V) × Y => (p.1, p.2.1.2)) (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) = (fun p : (Q × U × Xr) × V => P2 p.1 * KV' p.1 p.2) := by
     rw [hJ2b_eq, pc]; ext ⟨⟨q0, u0, xr0⟩, v'⟩
     have h1 : P2 (q0, u0, xr0) = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) (u0, xr0, q0) := by
       dsimp [P2]; rw [pc]; unfold push
       refine sc fun t _ => by split_ifs <;> simp_all
     have h2 : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.2)) J ((q0, u0, xr0), v') =
         push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J ((u0, xr0, q0), v') := by
       unfold push; refine sc fun t _ => by split_ifs <;> simp_all
     dsimp only [Function.comp_def, KV']; rw [h2, h1]
     exact (mcK (pPmf _ hJ) v0 (u0, xr0, q0) v').symm
   rw [heq] at hpush; exact hpush
 have hbX := (st_pb hP2.1 hKX hn hδ hstX).2
 have hbV := (st_pb hP2.1 hKV' hn hδ hstV).2
 have hprod : pP Kc2 (fun i => (q i, u i, xr i)) (fun i => (x i, v i)) = pP KX (fun i => (q i, u i, xr i)) x * pP KV' (fun i => (q i, u i, xr i)) v := by
   unfold pP Kc2 KX KV'; exact prod_mul_distrib
 have hce : cE P2 Kc2 = cE P2 KX + cE P2 KV' := cE_ip hP2 hKX hKV'
 rw [hprod, hce]
 calc pP KX (fun i => (q i, u i, xr i)) x * pP KV' (fun i => (q i, u i, xr i)) v ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE P2 KX) * (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE P2 KV') := mul_le_mul hbX hbV (pP_nn hKV'.1 _ _) (rp2p _).le
   _ = (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * (cE P2 KX + cE P2 KV')) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
lemma pPK3 {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) (xr0 : Xr) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (w : Fn n Wa) (u : Fn n U) (x : Fn n X) (xr : Fn n Xr) (v : Fn n V) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Pd := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J
   let Kc3 : (Q × Wa × U) → (X × Xr × V) → ℝ := fun s xxrv => pX (s.2.2, s.1) xxrv.1 * pXr (s.2.1, s.1) xxrv.2.1 * KV (s.2.2, xxrv.2.1, s.1) xxrv.2.2
   let K_J3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, xr0, v0), y0)
   STyp (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) δ (fun i => ((q i, w i, u i), ((x i, xr i, v i), y i))) →
   pP Kc3 (fun i => (q i, w i, u i)) (fun i => (x i, xr i, v i)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE Pd Kc3) := by
 intro J KV Pd Kc3 K_J3 hst
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPd : iP Pd := pPmf _ hJ
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
 let Kc2 : (Q × U × Xr) → (X × V) → ℝ := fun s xv => pX (s.2.1, s.1) xv.1 * KV (s.2.1, s.2.2, s.1) xv.2
 let KJ2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, v0), y0)
 let KXr : (Q × Wa × U) → Xr → ℝ := fun s a => pXr (s.2.1, s.1) a
 have hKXr : iK KXr := ⟨fun _ _ => hpXr.1 _ _, fun _ => hpXr.2 _⟩
 have hKc2 : iK Kc2 := by
   refine ⟨fun s xv => mn (hpX.1 _ _) (hKV.1 _ _), fun s => ?_⟩
   dsimp [Kc2]; rw [spt]
   simp_rw [← ms, hKV.2, mul_one, hpX.2]
 have hJ3_eq : (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨qwu, s⟩
   have h1 : Pd qwu = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) qwu := by
     dsimp [Pd]; rw [pc]; rfl
   change Pd qwu * _ = _
   rw [h1]; exact mcK (pPmf _ hJ) _ _ _
 have hJ2b_eq : (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨quxr, s⟩
   have h1 : P2 quxr = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) quxr := by
     dsimp [P2]; rw [pc]; rfl
   change P2 quxr * _ = _
   rw [h1]; exact mcK (pPmf _ hJ) _ _ _
 have hst2b : STyp (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) δ (fun i => ((q i, u i, xr i), ((x i, v i), y i))) := by
   have hpush := styp_push (fun p : (Q × Wa × U) × (X × Xr × V) × Y => ((p.1.1, p.1.2.2, p.2.1.2.1), ((p.2.1.1, p.2.1.2.2), p.2.2))) hst
   have heq : push (fun p : (Q × Wa × U) × (X × Xr × V) × Y => ((p.1.1, p.1.2.2, p.2.1.2.1), ((p.2.1.1, p.2.1.2.2), p.2.2))) (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) = (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) := by
     rw [hJ3_eq, hJ2b_eq, pc]; rfl
   rw [heq] at hpush; exact hpush
 have hP_QWUXr : (fun p : (Q × Wa × U) × Xr => Pd p.1 * KXr p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.1)) J := by
   ext ⟨⟨q0, w0, u0⟩, xr'⟩
   have hL : Pd (q0, w0, u0) = pQ q0 * pW q0 w0 * pU (w0, q0) u0 := by
     unfold Pd push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · rw [sum_eq_single w0]
       · rw [sum_eq_single u0]
         · simp_rw [ite_true, ← ms, hpV.2, mul_one]
           simp_rw [← ms]
           have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr : Yr, W (x'', xr'') (y, yr) = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
           simp_rw [hW1, mul_one, ← ms, hpXr.2, mul_one, ← ms, hpX.2, mul_one]
         · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
         · exact nu
       · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   rw [hL]; dsimp [KXr]; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · rw [sum_eq_single w0]
     · rw [sum_eq_single u0]
       · have h1 : ∀ x'' : X, ∑ xr'' : Xr, ∑ y : Y, ∑ yr : Yr, ∑ v' : V, (if ((q0, w0, u0), xr'') = ((q0, w0, u0), xr') then pQ q0 * pW q0 w0 * pU (w0, q0) u0 * pX (u0, q0) x'' * pXr (w0, q0) xr'' * W (x'', xr'') (y, yr) * pV (u0, xr'', yr, q0) v' else 0) = pQ q0 * pW q0 w0 * pU (w0, q0) u0 * pX (u0, q0) x'' * pXr (w0, q0) xr' := by
           intro x''; rw [sum_eq_single xr']
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             have hW1 : ∑ y : Y, ∑ yr : Yr, W (x'', xr') (y, yr) = 1 := by simpa [spt] using hW.2 (x'', xr')
             simp_rw [← ms]; rw [hW1, mul_one]
           · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
           · exact nu
         simp_rw [h1]
         calc (pQ q0 * pW q0 w0 * pU (w0, q0) u0) * pXr (w0, q0) xr' = (pQ q0 * pW q0 w0 * pU (w0, q0) u0 * pXr (w0, q0) xr') * ∑ x'' : X, pX (u0, q0) x'' := by rw [hpX.2, mul_one]
           _ = ∑ x'' : X, pQ q0 * pW q0 w0 * pU (w0, q0) u0 * pX (u0, q0) x'' * pXr (w0, q0) xr' := by rw [ms]; refine sc fun _ _ => by ring
       · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
       · exact nu
     · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hstXr : STyp (fun p : (Q × Wa × U) × Xr => Pd p.1 * KXr p.1 p.2) δ (fun i => ((q i, w i, u i), xr i)) := by
   have hpush := styp_push (fun p : (Q × Wa × U) × (X × Xr × V) × Y => (p.1, p.2.1.2.1)) hst
   have heq : push (fun p : (Q × Wa × U) × (X × Xr × V) × Y => (p.1, p.2.1.2.1)) (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) = (fun p : (Q × Wa × U) × Xr => Pd p.1 * KXr p.1 p.2) := by
     rw [hJ3_eq, hP_QWUXr, pc]; rfl
   rw [heq] at hpush; exact hpush
 have hbXr := (st_pb hPd.1 hKXr hn hδ hstXr).2
 have hb2b := pPK2b hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 hn hδ q u xr x v y hst2b
 have hprod : pP Kc3 (fun i => (q i, w i, u i)) (fun i => (x i, xr i, v i)) = pP KXr (fun i => (q i, w i, u i)) xr * pP Kc2 (fun i => (q i, u i, xr i)) (fun i => (x i, v i)) := by
   unfold pP Kc3 KXr Kc2; rw [← prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _ => by ring
 have hce : cE Pd Kc3 = cE Pd KXr + cE P2 Kc2 := by
   let e3 : (X × Xr × V) ≃ (Xr × (X × V)) :=
     ⟨fun s => (s.2.1, (s.1, s.2.2)), fun s => (s.2.1, s.1, s.2.2), fun _ => rfl, fun _ => rfl⟩
   have heqK : cE Pd Kc3 = cE Pd (fun s (p : Xr × (X × V)) => KXr s p.1 * Kc2 (s.1, s.2.2, p.1) p.2) := by
     unfold cE; refine sc fun s _ => ?_
     congr 1; unfold ent; rw [← Equiv.sum_comp e3.symm]
     refine sc fun p _ => ?_
     dsimp [Kc3, KXr, Kc2, e3]; congr 2; ring
   rw [heqK, cE_pk hPd hKXr (fun p : (Q × Wa × U) × Xr => (p.1.1, p.1.2.2, p.2)) hKc2]
   congr 1
   have hpush : push (fun p : (Q × Wa × U) × Xr => (p.1.1, p.1.2.2, p.2)) (fun p => Pd p.1 * KXr p.1 p.2) = P2 := by rw [hP_QWUXr, pc]; rfl
   rw [hpush]
 rw [hprod, hce]
 calc pP KXr (fun i => (q i, w i, u i)) xr * pP Kc2 (fun i => (q i, u i, xr i)) (fun i => (x i, v i)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE Pd KXr) * (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE P2 Kc2) := mul_le_mul hbXr hb2b (pP_nn hKc2.1 _ _) (rp2p _).le
   _ = (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * (cE Pd KXr + cE P2 Kc2)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
lemma pPK1 {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) (xr0 : Xr) (w0 : Wa) (u0 : U) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (w : Fn n Wa) (u : Fn n U) (x : Fn n X) (xr : Fn n Xr) (v : Fn n V) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Kc1 : Q → (Wa × U × X × Xr × V) → ℝ := fun q0 s => pW q0 s.1 * pU (s.1, q0) s.2.1 * pX (s.2.1, q0) s.2.2.1 * pXr (s.1, q0) s.2.2.2.1 * KV (s.2.1, s.2.2.2.1, q0) s.2.2.2.2
   let K_J1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((w0, u0, x0, xr0, v0), y0)
   STyp (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) δ (fun i => (q i, ((w i, u i, x i, xr i, v i), y i))) →
   pP Kc1 q (fun i => (w i, u i, x i, xr i, v i)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE pQ Kc1) := by
 intro J KV Kc1 K_J1 hst
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 let Pe := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1)) J
 let Pd := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J
 let KU : (Q × Wa) → U → ℝ := fun s a => pU (s.2, s.1) a
 have hKU : iK KU := ⟨fun _ _ => hpU.1 _ _, fun _ => hpU.2 _⟩
 let Kc3 : (Q × Wa × U) → (X × Xr × V) → ℝ := fun s xxrv => pX (s.2.2, s.1) xxrv.1 * pXr (s.2.1, s.1) xxrv.2.1 * KV (s.2.2, xxrv.2.1, s.1) xxrv.2.2
 have hKc3 : iK Kc3 := by
   refine ⟨fun s a => mn (mn (hpX.1 _ _) (hpXr.1 _ _)) (hKV.1 _ _), fun s => ?_⟩
   dsimp [Kc3]; simp_rw [spt]
   simp_rw [← ms, hKV.2, mul_one]; simp_rw [← ms, hpXr.2, mul_one]; exact hpX.2 _
 let K_J3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, xr0, v0), y0)
 have hPQ_eq : push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J = pQ := by
   ext q0; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · simp_rw [ite_true, ← ms, hpV.2, mul_one]
     have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr : Yr, W (x'', xr'') (y, yr) = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
     simp_rw [← ms]; simp_rw [hW1, mul_one]
     simp_rw [← ms, hpXr.2, mul_one]
     simp_rw [← ms, hpX.2, mul_one]
     simp_rw [← ms, hpU.2, mul_one]
     simp_rw [← ms, hpW.2, mul_one]
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hJ1_eq : (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨q0, s⟩
   have h1 : pQ q0 = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) q0 := by
     rw [pc]; exact (congrFun hPQ_eq q0).symm
   change pQ q0 * _ = _
   rw [h1]; exact mcK (pPmf _ hJ) _ _ _
 have hJ3_eq : (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨qwu, s⟩
   have h1 : Pd qwu = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) qwu := by
     dsimp [Pd]; rw [pc]; rfl
   change Pd qwu * _ = _
   rw [h1]; exact mcK (pPmf _ hJ) _ _ _
 have hP_QW_eq : (fun p : Q × Wa => pQ p.1 * pW p.1 p.2) = Pe := by
   ext ⟨q0, w'⟩; unfold Pe push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · rw [sum_eq_single w']
     · simp_rw [ite_true, ← ms, hpV.2, mul_one]
       have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr : Yr, W (x'', xr'') (y, yr) = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
       simp_rw [← ms]; simp_rw [hW1, mul_one]
       simp_rw [← ms, hpXr.2, mul_one]
       simp_rw [← ms, hpX.2, mul_one]
       simp_rw [← ms, hpU.2, mul_one]
     · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hP_QWU_eq : (fun p : (Q × Wa) × U => Pe p.1 * KU p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.1)) J := by
   ext ⟨⟨q0, w'⟩, u'⟩
   have h1 : Pe (q0, w') = pQ q0 * pW q0 w' := (congrFun hP_QW_eq (q0, w')).symm
   rw [h1]; dsimp [KU]; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · rw [sum_eq_single w']
     · rw [sum_eq_single u']
       · simp_rw [ite_true, ← ms, hpV.2, mul_one]
         have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr : Yr, W (x'', xr'') (y, yr) = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
         simp_rw [← ms]; simp_rw [hW1, mul_one]
         simp_rw [← ms, hpXr.2, mul_one]
         simp_rw [← ms, hpX.2, mul_one]
       · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
       · exact nu
     · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hstW : STyp (fun p : Q × Wa => pQ p.1 * pW p.1 p.2) δ (fun i => (q i, w i)) := by
   have hpush := styp_push (fun p : Q × (Wa × U × X × Xr × V) × Y => (p.1, p.2.1.1)) hst
   have heq : push (fun p : Q × (Wa × U × X × Xr × V) × Y => (p.1, p.2.1.1)) (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) = (fun p : Q × Wa => pQ p.1 * pW p.1 p.2) := by
     rw [hJ1_eq, hP_QW_eq, pc]; rfl
   rw [heq] at hpush; exact hpush
 have hstU : STyp (fun p : (Q × Wa) × U => Pe p.1 * KU p.1 p.2) δ (fun i => ((q i, w i), u i)) := by
   have hpush := styp_push (fun p : Q × (Wa × U × X × Xr × V) × Y => ((p.1, p.2.1.1), p.2.1.2.1)) hst
   have heq : push (fun p : Q × (Wa × U × X × Xr × V) × Y => ((p.1, p.2.1.1), p.2.1.2.1)) (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) = (fun p : (Q × Wa) × U => Pe p.1 * KU p.1 p.2) := by
     rw [hJ1_eq, hP_QWU_eq, pc]; rfl
   rw [heq] at hpush; exact hpush
 have hst3 : STyp (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) δ (fun i => ((q i, w i, u i), ((x i, xr i, v i), y i))) := by
   have hpush := styp_push (fun p : Q × (Wa × U × X × Xr × V) × Y => ((p.1, p.2.1.1, p.2.1.2.1), (p.2.1.2.2, p.2.2))) hst
   have heq : push (fun p : Q × (Wa × U × X × Xr × V) × Y => ((p.1, p.2.1.1, p.2.1.2.1), (p.2.1.2.2, p.2.2))) (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) = (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) := by
     rw [hJ1_eq, hJ3_eq, pc]; rfl
   rw [heq] at hpush; exact hpush
 have hbW := (st_pb hpQ.1 hpW hn hδ hstW).2
 have hbU := (st_pb (pPmf _ hJ).1 hKU hn hδ hstU).2
 have hb3 := pPK3 hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 xr0 hn hδ q w u x xr v y hst3
 have hprod : pP Kc1 q (fun i => (w i, u i, x i, xr i, v i)) = pP pW q w * pP KU (fun i => (q i, w i)) u * pP Kc3 (fun i => (q i, w i, u i)) (fun i => (x i, xr i, v i)) := by
   unfold pP Kc1 KU Kc3; rw [← prod_mul_distrib, ← prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _ => by ring
 have hce : cE pQ Kc1 = cE pQ pW + cE Pe KU + cE Pd Kc3 := by
   let K_U3 : (Q × Wa) → (U × (X × Xr × V)) → ℝ := fun qw s => KU qw s.1 * Kc3 (qw.1, qw.2, s.1) s.2
   have hK_U3 : iK K_U3 := by
     refine ⟨fun qw s => mn (hKU.1 _ _) (hKc3.1 _ _), fun qw => ?_⟩
     dsimp [K_U3]; rw [spt]; simp_rw [← ms, hKc3.2, mul_one, hKU.2]
   have h1 : cE pQ Kc1 = cE pQ (fun q0 (s : Wa × (U × (X × Xr × V))) => pW q0 s.1 * K_U3 (q0, s.1) s.2) := by
     unfold cE; refine sc fun q0 _ => ?_
     congr 1; unfold ent; refine sc fun s _ => ?_
     dsimp [Kc1, K_U3, KU, Kc3]; congr 2; ring
   rw [h1, cE_pk hpQ hpW (fun p : Q × Wa => p) hK_U3]
   have hpush1 : push (fun p : Q × Wa => p) (fun p : Q × Wa => pQ p.1 * pW p.1 p.2) = Pe := by
     rw [hP_QW_eq]; ext x; unfold push; rw [sum_eq_single x]
     · simp
     · intro b _ hb; simp [hb]
     · exact nu
   rw [hpush1, cE_pk (pPmf _ hJ) hKU (fun p : (Q × Wa) × U => (p.1.1, p.1.2, p.2)) hKc3]
   have hpush2 : push (fun p : (Q × Wa) × U => (p.1.1, p.1.2, p.2)) (fun p : (Q × Wa) × U => Pe p.1 * KU p.1 p.2) = Pd := by rw [hP_QWU_eq, pc]; rfl
   rw [hpush2]; ring
 rw [hprod, hce]
 calc pP pW q w * pP KU (fun i => (q i, w i)) u * pP Kc3 (fun i => (q i, w i, u i)) (fun i => (x i, xr i, v i)) ≤ ((2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE pQ pW) * (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE Pe KU)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * cE Pd Kc3) := mul_le_mul (mul_le_mul hbW hbU (pP_nn hKU.1 _ _) (rp2p _).le) hb3 (pP_nn hKc3.1 _ _) (mn (rp2p _).le (rp2p _).le)
   _ = (2 : ℝ) ^ (-(n : ℝ) * (1 - δ) * (cE pQ pW + cE Pe KU + cE Pd Kc3)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
noncomputable def t7KA {X Xr Y Yr Q Wa U : Type*} (W : X × Xr → Y × Yr → ℝ) (pW : Q → Wa → ℝ) (pXr : Wa × Q → Xr → ℝ) (pU : Wa × Q → U → ℝ) (pX : U × Q → X → ℝ) : Q → (Wa × Xr × U × X × Y × Yr) → ℝ := fun q0 s => pW q0 s.1 * pXr (s.1, q0) s.2.1 * pU (s.1, q0) s.2.2.1 * pX (s.2.2.1, q0) s.2.2.2.1 * W (s.2.2.2.1, s.2.1) (s.2.2.2.2.1, s.2.2.2.2.2)
lemma t7KAllK {X Xr Y Yr Q Wa U : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Wa] [Fintype U] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pW : Q → Wa → ℝ} (hpW : iK pW) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) : iK (t7KA W pW pXr pU pX) := by
 refine ⟨fun q0 s => mn (mn (mn (mn (hpW.1 _ _) (hpXr.1 _ _)) (hpU.1 _ _)) (hpX.1 _ _)) (hW.1 _ _), fun q0 => ?_⟩
 unfold t7KA; simp_rw [spt]
 have hW1 : ∀ x xr, ∑ y : Y, ∑ yr : Yr, W (x, xr) (y, yr) = 1 := fun x xr => by simpa [spt] using hW.2 (x, xr)
 simp_rw [← ms]; simp_rw [hW1, mul_one]
 simp_rw [← ms, hpX.2, mul_one]
 simp_rw [← ms, hpU.2, mul_one]
 simp_rw [← ms, hpXr.2, mul_one]
 exact hpW.2 q0
lemma pQ_t7 {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} {pQ : Q → ℝ} {pW : Q → Wa → ℝ} {pU : Wa × Q → U → ℝ} {pX : U × Q → X → ℝ} {pXr : Wa × Q → Xr → ℝ} {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) : (fun p : Q × (Wa × Xr × U × X × Y × Yr) => pQ p.1 * t7KA W pW pXr pU pX p.1 p.2) =
   push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.2.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1))) (thm7Joint W pQ pW pU pX pXr pV) := by
 ext ⟨q0, w0, xr0, u0, x0, y0, yr0⟩
 unfold push thm7Joint t7KA; simp_rw [spt]
 rw [sum_eq_single q0]
 · rw [sum_eq_single w0]
   · rw [sum_eq_single u0]
     · rw [sum_eq_single x0]
       · rw [sum_eq_single xr0]
         · rw [sum_eq_single y0]
           · rw [sum_eq_single yr0]
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]; ring
             · intro yr' _ hyr'; exact sz0 fun _ => by simp [hyr']
             · exact nu
           · intro y' _ hy'; exact sz2 fun _ _ =>by simp [hy']
           · exact nu
         · intro xr' _ hxr'; exact sz3 fun _ _ _ =>by simp [hxr']
         · exact nu
       · intro x' _ hx'; exact sz4 fun _ _ _ _ =>by simp [hx']
       · exact nu
     · intro u' _ hu'; exact sz5 fun _ _ _ _ _ =>by simp [hu']
     · exact nu
   · intro w' _ hw'; exact sz6 fun _ _ _ _ _ _ =>by simp [hw']
   · exact nu
 · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
 · exact nu
lemma sa_t7 {X Xr Y Yr Q Wa U : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Wa] [Fintype U] (W : X × Xr → Y × Yr → ℝ) (pW : Q → Wa → ℝ) (pXr : Wa × Q → Xr → ℝ) (pU : Wa × Q → U → ℝ) (pX : U × Q → X → ℝ) {n : ℕ} (q : Fn n Q) (g : (Fn n Wa) → (Fn n Xr) → (Fn n U) → (Fn n X) → (Fn n Y) → (Fn n Yr) → ℝ) : ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr, ∑ y, (∏ i, W (x i, xr i) (y i, yr i)) * g w xr u x y yr = ∑ s : Fin n → Wa × Xr × U × X × Y × Yr, pP (t7KA W pW pXr pU pX) q s * g (fun i => (s i).1) (fun i => (s i).2.1) (fun i => (s i).2.2.1) (fun i => (s i).2.2.2.1) (fun i => (s i).2.2.2.2.1) (fun i => (s i).2.2.2.2.2) := by
 let e : (Fin n → Wa × Xr × U × X × Y × Yr) ≃ (Fn n Wa) × (Fn n Xr) × (Fn n U) × (Fn n X) × (Fn n Yr) × (Fn n Y) :=
   ⟨fun s => (fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2.1, fun i => (s i).2.2.2.1, fun i => (s i).2.2.2.2.2, fun i => (s i).2.2.2.2.1), fun p i => (p.1 i, p.2.1 i, p.2.2.1 i, p.2.2.2.1 i, p.2.2.2.2.2 i, p.2.2.2.2.1 i), fun _ => rfl, fun _ => rfl⟩
 symm; rw [← Equiv.sum_comp e.symm]; simp_rw [spt]; symm
 simp_rw [ms]
 refine sc fun w _ => sc fun xr _ => sc fun u _ => sc fun x _ => sc fun yr _ => sc fun y _ => ?_
 dsimp [e]; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
 congr 1; unfold pP t7KA
 simp_rw [← prod_mul_distrib]
lemma pPKAll {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (w0 : Wa) (x0 : X) (y0 : Y) (u0 : U) (xr0 : Xr) (yr0 : Yr) {n : ℕ} (hn : 0 < n) {δ : ℝ} {q : Fn n Q} (hq : STyp pQ δ q) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KUxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, xr0, yr0)
   let KWxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J) (w0, x0, y0)
   ∀ s : Fin n → Wa × Xr × U × X × Y × Yr, pP (t7KA W pW pXr pU pX) q s = pP KUxy q (fun i => ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2)) * pP KWxy (fun i => (q i, (s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2)) (fun i => ((s i).1, (s i).2.2.2.1, (s i).2.2.2.2.1)) := by
 intro J KUxy KWxy s
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPQ : push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J = pQ := by
   ext q0; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · simp_rw [ite_true, ← ms, hpV.2, mul_one]
     have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr : Yr, W (x'', xr'') (y, yr) = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
     simp_rw [← ms]; simp_rw [hW1, mul_one]
     simp_rw [← ms, hpXr.2, mul_one]
     simp_rw [← ms, hpX.2, mul_one]
     simp_rw [← ms, hpU.2, mul_one]
     simp_rw [← ms, hpW.2, mul_one]
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 unfold pP; rw [← prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _ => ?_
 have hqi_ne : pQ (q i) ≠ 0 := fun h0 => styp_zero_of_P_zero hn hq h0
 suffices hmul : pQ (q i) * t7KA W pW pXr pU pX (q i) (s i) = pQ (q i) * (KUxy (q i) ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2) * KWxy (q i, (s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2) ((s i).1, (s i).2.2.2.1, (s i).2.2.2.2.1)) from mul_left_cancel₀ hqi_ne hmul
 have h1 : pQ (q i) * KUxy (q i) ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J (q i, ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2)) := by
   have hp1 : pQ (q i) = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J) (q i) := by
     rw [pc]; exact (congrFun hPQ (q i)).symm
   rw [hp1]; exact mcK (pPmf _ hJ) _ _ _
 have h2 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J (q i, ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2)) * KWxy (q i, (s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2) ((s i).1, (s i).2.2.2.1, (s i).2.2.2.2.1) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J ((q i, (s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2), ((s i).1, (s i).2.2.2.1, (s i).2.2.2.2.1)) := by
   have hp2 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J (q i, ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2)) =
       push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J) (q i, (s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2) := by
     rw [pc]; rfl
   rw [hp2]; exact mcK (pPmf _ hJ) _ _ _
 rw [← mul_assoc, h1, h2]
 have h3 := congrFun (pQ_t7 (W := W) (pQ := pQ) (pW := pW) (pU := pU) (pX := pX) (pXr := pXr) hpV) (q i, s i)
 dsimp only at h3; rw [h3]
 rcases s i with ⟨w', xr', u', x', y', yr'⟩
 unfold push; refine sc fun t _ => by split_ifs <;> simp_all <;> rfl
lemma pPKUXrYr {X Xr Y Yr Q Wa U V : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (u0 : U) (xr0 : Xr) (yr0 : Yr) {n : ℕ} (hn : 0 < n) {δ : ℝ} {q : Fn n Q} (hq : STyp pQ δ q) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KUxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, xr0, yr0)
   let KUx := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J) (u0, xr0)
   let K_Yr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   ∀ (u : Fn n U) (xr : Fn n Xr) (yr : Fn n Yr), pP KUxy q (fun i => (u i, xr i, yr i)) = pP KUx q (fun i => (u i, xr i)) * pP K_Yr (fun i => (q i, u i, xr i)) yr := by
 intro J KUxy KUx K_Yr u xr yr
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPQ : push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J = pQ := by
   ext q0; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · simp_rw [ite_true, ← ms, hpV.2, mul_one]
     have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr' : Yr, W (x'', xr'') (y, yr') = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
     simp_rw [← ms]; simp_rw [hW1, mul_one]
     simp_rw [← ms, hpXr.2, mul_one]
     simp_rw [← ms, hpX.2, mul_one]
     simp_rw [← ms, hpU.2, mul_one]
     simp_rw [← ms, hpW.2, mul_one]
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 unfold pP; rw [← prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _ => ?_
 have hqi_ne : pQ (q i) ≠ 0 := fun h0 => styp_zero_of_P_zero hn hq h0
 suffices hmul : pQ (q i) * KUxy (q i) (u i, xr i, yr i) = pQ (q i) * (KUx (q i) (u i, xr i) * K_Yr (q i, u i, xr i) (yr i)) from mul_left_cancel₀ hqi_ne hmul
 have hL : pQ (q i) * KUxy (q i) (u i, xr i, yr i) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J (q i, (u i, xr i, yr i)) := by
   have hp1 : pQ (q i) = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J) (q i) := by
     rw [pc]; exact (congrFun hPQ (q i)).symm
   rw [hp1]; exact mcK (pPmf _ hJ) _ _ _
 have hR1 : pQ (q i) * KUx (q i) (u i, xr i) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J (q i, (u i, xr i)) := by
   have hp1 : pQ (q i) = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J) (q i) := by
     rw [pc]; exact (congrFun hPQ (q i)).symm
   rw [hp1]; exact mcK (pPmf _ hJ) _ _ _
 have hR2 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J (q i, (u i, xr i)) * K_Yr (q i, u i, xr i) (yr i) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J ((q i, u i, xr i), yr i) := by
   have hp2 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J (q i, (u i, xr i)) =
       push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) (q i, u i, xr i) := by
     rw [pc]; rfl
   rw [hp2]; exact mcK (pPmf _ hJ) _ _ _
 rw [hL, ← mul_assoc, hR1, hR2]
 unfold push; refine sc fun t _ => by split_ifs <;> simp_all
lemma eE4 {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (w0 : Wa) (x0 : X) (y0 : Y) (u0 : U) (xr0 : Xr) (yr0 : Yr) (v0 : V) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let P3 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   let P7 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   ∃ C : ℝ, 0 ≤ C ∧ ∀ {n K S : ℕ} (hn : 0 < n) (hK : 0 < K) (hS : 0 < S) {δ₀ δ₂ : ℝ} (hd2p : 0 < δ₂) (hδ₂_lt : δ₂ < 1) {q : Fn n Q} (hq : STyp pQ δ₀ q),
       let δ₃ := δ₂ + δ₂ + δ₂ * δ₂
       let dKS : Fin K × Fin S := (⟨0, hK⟩, ⟨0, hS⟩)
       let vHat (u : Fn n U) (xr : Fn n Xr) (yr : Fn n Yr) (vt : VT K S n V) : Fn n V := vt (pF (fun ks => STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i))) dKS)
       ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vHat u xr yr vt i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, w i, u i, x i, xr i, y i, vHat u xr yr vt i)) then (1 : ℝ) else 0) ≤ C / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) := by
 intro J KV P3 P7
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 let KUxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, xr0, yr0)
 let KWxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J) (w0, x0, y0)
 have hK_UXrYr : iK KUxy := cK_K (pPmf _ hJ) (u0, xr0, yr0)
 have hKWx : iK KWxy := cK_K (pPmf _ hJ) (w0, x0, y0)
 let K_markov : (Q × U × Xr × Yr × V) → (Wa × X × Y) → ℝ := fun s wxy => KWxy (s.1, s.2.1, s.2.2.1, s.2.2.2.1) wxy
 have hK_markov : iK K_markov := ⟨fun s a => hKWx.1 _ a, fun s => hKWx.2 _⟩
 have hMarkov_law : (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => P3 p.1 * K_markov p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J := by
   ext ⟨⟨q0, u', xr', yr', v'⟩, ⟨w', x', y'⟩⟩
   have hP5 : P3 (q0, u', xr', yr', v') =
       push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1)) J (q0, u', xr', yr') * pV (u', xr', yr', q0) v' := by
     let eV : (T8 Q Wa U X Xr Y Yr V) ≃ (Q × Wa × U × X × Xr × Y × Yr) × V :=
       ⟨fun t => ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1), t.2.2.2.2.2.2.2), fun p => (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2, p.2), fun _ => rfl, fun _ => rfl⟩
     unfold P3 push J thm7Joint
     rw [← Equiv.sum_comp eV.symm, spt]
     conv_rhs => rw [← Equiv.sum_comp eV.symm, spt]
     rw [sm]
     refine sc fun s _ => ?_
     dsimp [eV]
     by_cases hs : (s.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2) = (q0, u', xr', yr')
     · rcases s with ⟨q1, w1, u1, x1, xr1, y1, yr1⟩
       simp only [Prod.mk.injEq] at hs
       rcases hs with ⟨rfl, rfl, rfl, rfl⟩
       rw [sum_eq_single v']
       · simp only [ite_true]; rw [← ms, hpV.2, mul_one]
       · intro v'' _ hv''; simp [hv'']
       · exact nu
     · have hL0 : ∑ v'' : V, (if (s.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2, v'') = (q0, u', xr', yr', v') then pQ s.1 * pW s.1 s.2.1 * pU (s.2.1, s.1) s.2.2.1 * pX (s.2.2.1, s.1) s.2.2.2.1 * pXr (s.2.1, s.1) s.2.2.2.2.1 * W (s.2.2.2.1, s.2.2.2.2.1) (s.2.2.2.2.2.1, s.2.2.2.2.2.2) * pV (s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2, s.1) v'' else 0) = 0 := sz0 fun v'' => if_neg fun h => hs (by
           simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
       trans (0 : ℝ)
       · exact sz0 fun v'' => if_neg fun h => hs (by
           simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
       · symm; exact mul_eq_zero_of_left (sz0 fun _ => if_neg hs) _
   have h4 : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1)) J (q0, u', xr', yr') * KWxy (q0, u', xr', yr') (w', x', y') =
       push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J ((q0, u', xr', yr'), (w', x', y')) := by
     have hp : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1)) J (q0, u', xr', yr') =
         push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J) (q0, u', xr', yr') := by
       rw [pc]; rfl
     rw [hp]; exact mcK (pPmf _ hJ) _ _ _
   dsimp [K_markov]; rw [hP5, mul_right_comm, h4]
   have hL : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J ((q0, u', xr', yr'), (w', x', y')) = pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x' * pXr (w', q0) xr' * W (x', xr') (y', yr') := by
     unfold push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · rw [sum_eq_single w']
       · rw [sum_eq_single u']
         · rw [sum_eq_single x']
           · rw [sum_eq_single xr']
             · rw [sum_eq_single y']
               · rw [sum_eq_single yr']
                 · simp_rw [ite_true, ← ms, hpV.2, mul_one]
                 · intro yr'' _ hyr''; exact sz0 fun _ => by simp [hyr'']
                 · exact nu
               · intro y'' _ hy''; exact sz2 fun _ _ =>by simp [hy'']
               · exact nu
             · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
             · exact nu
           · intro x'' _ hx''; exact sz4 fun _ _ _ _ =>by simp [hx'']
           · exact nu
         · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
         · exact nu
       · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   have hR : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J ((q0, u', xr', yr', v'), (w', x', y')) = J (q0, w', u', x', xr', y', yr', v') := by
     unfold push; rw [sum_eq_single (q0, w', u', x', xr', y', yr', v')]
     · simp
     · intro t _ ht; simp only [ite_eq_right_iff]; intro heq; exfalso; apply ht
       rcases t with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
       simp only [Prod.mk.injEq] at heq
       rcases heq with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl
     · exact nu
   rw [hL, hR]; rfl
 obtain ⟨C, hC_nn, hCheb⟩ := st_ch (pPmf _ hJ : iP P3) hK_markov
 refine ⟨C, hC_nn, ?_⟩
 intro n K S hn hK hS δ₀ δ₂ hd2p hδ₂_lt q hq δ₃ dKS vHat
 have hsw : ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vHat u xr yr vt i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, w i, u i, x i, xr i, y i, vHat u xr yr vt i)) then (1 : ℝ) else 0) = ∑ s : Fin n → Wa × Xr × U × X × Y × Yr, pP (t7KA W pW pXr pU pX) q s * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => ((s i).2.2.1, (s i).2.1, q i)) (vt ks)) * (if STyp P3 δ₂ (fun i => (q i, (s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2, vHat (fun j => (s j).2.2.1) (fun j => (s j).2.1) (fun j => (s j).2.2.2.2.2) vt i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, (s i).1, (s i).2.2.1, (s i).2.2.2.1, (s i).2.1, (s i).2.2.2.2.1, vHat (fun j => (s j).2.2.1) (fun j => (s j).2.1) (fun j => (s j).2.2.2.2.2) vt i)) then (1 : ℝ) else 0) := by
   rw [← sa_t7 W pW pXr pU pX q (fun w xr u x y yr => ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * (if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vHat u xr yr vt i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, w i, u i, x i, xr i, y i, vHat u xr yr vt i)) then (1 : ℝ) else 0))]
   refine sc fun w _ => congrArg _ (sc fun xr _ =>
     congrArg _ (sc fun u _ => congrArg _ (sc fun x _ => ?_)))
   simp_rw [ms]; rw [scc]
   refine sc fun yr _ => ?_; rw [scc]
   refine sc fun y _ => sc fun vt _ => by ring
 rw [hsw]
 let eSplit : (Fin n → Wa × Xr × U × X × Y × Yr) ≃ (Fin n → U × Xr × Yr) × (Fin n → Wa × X × Y) :=
   ⟨fun s => (fun i => ((s i).2.2.1, (s i).2.1, (s i).2.2.2.2.2), fun i => ((s i).1, (s i).2.2.2.1, (s i).2.2.2.2.1)), fun p i => ((p.2 i).1, (p.1 i).2.1, (p.1 i).1, (p.2 i).2.1, (p.2 i).2.2, (p.1 i).2.2), fun _ => rfl, fun _ => rfl⟩
 rw [← Equiv.sum_comp eSplit.symm, spt]
 have hfac := pPKAll hW hpQ hpW hpU hpX hpXr hpV w0 x0 y0 u0 xr0 yr0 hn hq
 have hinner : ∀ (a : Fin n → U × Xr × Yr) (vt : VT K S n V),
     let vh := vHat (fun i => (a i).1) (fun i => (a i).2.1) (fun i => (a i).2.2) vt
     ∑ b : Fin n → Wa × X × Y, pP KWxy (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2)) b * (if STyp P3 δ₂ (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2, vh i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, (b i).1, (a i).1, (b i).2.1, (a i).2.1, (b i).2.2, vh i)) then (1 : ℝ) else 0) ≤
     C / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) := by
   intro a vt vh
   by_cases hvh : STyp P3 δ₂ (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2, vh i))
   · have hch := hCheb hn hd2p.le hδ₂_lt hd2p hvh
     refine le_trans (sl fun b _ => ?_) hch
     by_cases hfull : STyp (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => P3 p.1 * K_markov p.1 p.2) δ₃ (fun i => ((q i, (a i).1, (a i).2.1, (a i).2.2, vh i), b i))
     · have hpush := styp_push (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => (p.1.1, p.2.1, p.1.2.1, p.2.2.1, p.1.2.2.1, p.2.2.2, p.1.2.2.2.2)) hfull
       have heq : push (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => (p.1.1, p.2.1, p.1.2.1, p.2.2.1, p.1.2.2.1, p.2.2.2, p.1.2.2.2.2)) (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => P3 p.1 * K_markov p.1 p.2) = P7 := by
         rw [hMarkov_law, pc]; rfl
       rw [heq] at hpush
       change _ ≤ if STyp (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => P3 p.1 * K_markov p.1 p.2) δ₃ (fun i => ((q i, (a i).1, (a i).2.1, (a i).2.2, vh i), b i)) then 0 else _
       rw [if_neg (fun h => h.2 hpush), mul_zero, if_pos hfull]
     · change _ ≤ if STyp (fun p : (Q × U × Xr × Yr × V) × (Wa × X × Y) => P3 p.1 * K_markov p.1 p.2) δ₃ (fun i => ((q i, (a i).1, (a i).2.1, (a i).2.2, vh i), b i)) then 0 else _
       rw [if_neg hfull]
       have hnn : 0 ≤ pP KWxy (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2)) b := pP_nn hKWx.1 _ _
       split_ifs
       · rw [mul_one]; exact le_rfl
       · rw [mul_zero]; exact pP_nn hK_markov.1 _ _
   · simp only [hvh, false_and, ite_false, mul_zero, sum_const_zero]
     exact div_nonneg hC_nn (mn (mn (ncn n) (by linarith)) (sq_nonneg _))
 calc ∑ a : Fin n → U × Xr × Yr, ∑ b : Fin n → Wa × X × Y, pP (t7KA W pW pXr pU pX) q (eSplit.symm (a, b)) * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => ((a i).1, (a i).2.1, q i)) (vt ks)) * (if STyp P3 δ₂ (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2, vHat (fun j => (a j).1) (fun j => (a j).2.1) (fun j => (a j).2.2) vt i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, (b i).1, (a i).1, (b i).2.1, (a i).2.1, (b i).2.2, vHat (fun j => (a j).1) (fun j => (a j).2.1) (fun j => (a j).2.2) vt i)) then (1 : ℝ) else 0) = ∑ a : Fin n → U × Xr × Yr, pP KUxy q a * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => ((a i).1, (a i).2.1, q i)) (vt ks)) * ∑ b : Fin n → Wa × X × Y, pP KWxy (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2)) b * (if STyp P3 δ₂ (fun i => (q i, (a i).1, (a i).2.1, (a i).2.2, vHat (fun j => (a j).1) (fun j => (a j).2.1) (fun j => (a j).2.2) vt i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, (b i).1, (a i).1, (b i).2.1, (a i).2.1, (b i).2.2, vHat (fun j => (a j).1) (fun j => (a j).2.1) (fun j => (a j).2.2) vt i)) then (1 : ℝ) else 0) := by
         refine sc fun a _ => ?_
         simp_rw [hfac, ms]; rw [scc]
         refine sc fun b _ => sc fun vt _ => by dsimp [eSplit]; ring
   _ ≤ ∑ a : Fin n → U × Xr × Yr, pP KUxy q a * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => ((a i).1, (a i).2.1, q i)) (vt ks)) * (C / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2)) := sl fun a _ => ml (sl fun vt _ => ml (hinner a vt) (prod_nonneg fun ks _ => pP_nn hKV.1 _ _)) (pP_nn hK_UXrYr.1 _ _)
   _ = C / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) := by
         have hv1 : ∀ a : Fin n → U × Xr × Yr, ∑ vt : VT K S n V, ∏ ks : Fin K × Fin S, pP KV (fun i => ((a i).1, (a i).2.1, q i)) (vt ks) = 1 := by
           intro a; rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => ((a i).1, (a i).2.1, q i)) v)]
           exact p1 fun ks _ => pP_s1 hKV _
         simp_rw [← sm, hv1, one_mul]
         rw [← sm, pP_s1 hK_UXrYr q, one_mul]
lemma eE3 {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (w0 : Wa) (x0 : X) (y0 : Y) (u0 : U) (xr0 : Xr) (yr0 : Yr) (v0 : V) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let K_Yr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   let KVYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) (v0, yr0)
   let P3 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   ∃ C : ℝ, 0 ≤ C ∧ ∀ {n K S : ℕ} (hn : 0 < n) {δ₀ δ₁ : ℝ} (hd0p : 0 < δ₀) (hδ₀_lt : δ₀ < 1) (hδ₁_eq : δ₁ = δ₀ + δ₀ + δ₀ * δ₀) (hδ₁_lt : δ₁ < 1) {q : Fn n Q} (hq : STyp pQ δ₀ q),
       let δ₂ := δ₁ + δ₁ + δ₁ * δ₁
       ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then (1 : ℝ) else 0) ≤ C / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) + C / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + Real.exp (-((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 (fun s v => KV (s.2.1, s.2.2, s.1) v) + (1 + δ₂) * cE P2 K_Yr - (1 - δ₂) * cE P2 KVYr))) := by
 intro J KV P2 K_Yr KVYr P3
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hP2 : iP P2 := pPmf _ hJ
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 let KV' : (Q × U × Xr) → V → ℝ := fun s v => KV (s.2.1, s.2.2, s.1) v
 have hKV' : iK KV' := ⟨fun _ _ => hKV.1 _ _, fun _ => hKV.2 _⟩
 let KUxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, xr0, yr0)
 let KWxy := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) J) (w0, x0, y0)
 let KUx := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J) (u0, xr0)
 have hKUx : iK KUx := cK_K (pPmf _ hJ) (u0, xr0)
 have hKWx : iK KWxy := cK_K (pPmf _ hJ) (w0, x0, y0)
 have hKYr : iK K_Yr := cK_K (pPmf _ hJ) yr0
 have hKVr : iK KVYr := cK_K (pPmf _ hJ) (v0, yr0)
 obtain ⟨C1, hC1_nn, hC1⟩ := st_ch hpQ hKUx
 obtain ⟨C2, hC2_nn, hC2⟩ := st_ch hP2 hKYr
 obtain ⟨C3, hC3_nn, hC3⟩ := st_ch hP2 hKVr
 refine ⟨C1 + C2 + 2 * C3, by positivity, ?_⟩
 intro n K S hn δ₀ δ₁ hd0p hδ₀_lt hδ₁_eq hδ₁_lt q hq δ₂
 have hd1p : 0 < δ₁ := by rw [hδ₁_eq]; positivity
 have hδ₂_nn : 0 ≤ δ₂ := by dsimp [δ₂]; positivity
 let pM (u : Fn n U) (xr : Fn n Xr) (yr : Fn n Yr) : ℝ := ∑ v : Fn n V, if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, v i)) then 0 else pP KV (fun i => (u i, xr i, q i)) v
 have hvp : ∀ (u : Fn n U) (xr : Fn n Xr) (yr : Fn n Yr), ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * (if ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then (1 : ℝ) else 0) = (pM u xr yr) ^ (K * S) := by
   intro u xr yr
   have hprod : ∀ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * (if ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then (1 : ℝ) else 0) = ∏ ks : Fin K × Fin S, (if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then 0 else pP KV (fun i => (u i, xr i, q i)) (vt ks)) := by
     intro vt
     by_cases hall : ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i))
     · rw [if_pos hall, mul_one]
       exact Finset.prod_congr rfl fun ks _ => by rw [if_neg (hall ks)]
     · simp only [hall, ite_false, mul_zero]; push Not at hall
       obtain ⟨ks0, hks0⟩ := hall
       exact (Finset.prod_eq_zero (mem_univ ks0) (by simp [hks0])).symm
   simp_rw [hprod]
   rw [← Fintype.prod_sum (fun ks v => if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, v i)) then 0 else pP KV (fun i => (u i, xr i, q i)) v)]
   simp [pM, Finset.prod_const, Fintype.card_prod]
 have hcl : ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then (1 : ℝ) else 0) = ∑ ux : Fin n → U × Xr, pP KUx q ux * ∑ yr : Fn n Yr, pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S) := by
   have h1 : ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks : Fin K × Fin S, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then (1 : ℝ) else 0) = ∑ s : Fin n → Wa × Xr × U × X × Y × Yr, pP (t7KA W pW pXr pU pX) q s * (pM (fun i => (s i).2.2.1) (fun i => (s i).2.1) (fun i => (s i).2.2.2.2.2)) ^ (K * S) := by
     rw [← sa_t7 W pW pXr pU pX q (fun _ xr u _ _ yr => (pM u xr yr) ^ (K * S))]
     refine sc fun w _ => congrArg _ (sc fun xr _ =>
       congrArg _ (sc fun u _ => congrArg _ (sc fun x _ => ?_)))
     simp_rw [ms]; rw [scc]
     refine sc fun yr _ => ?_; rw [scc]
     refine sc fun y _ => ?_
     rw [← hvp u xr yr, ms, ms]
     refine sc fun vt _ => by ring
   rw [h1]
   let eSplit : (Fin n → Wa × Xr × U × X × Y × Yr) ≃ (Fin n → U × Xr) × (Fn n Yr) × (Fin n → Wa × X × Y) :=
     ⟨fun s => (fun i => ((s i).2.2.1, (s i).2.1), fun i => (s i).2.2.2.2.2, fun i => ((s i).1, (s i).2.2.2.1, (s i).2.2.2.2.1)), fun p i => ((p.2.2 i).1, (p.1 i).2, (p.1 i).1, (p.2.2 i).2.1, (p.2.2 i).2.2, p.2.1 i), fun _ => rfl, fun _ => rfl⟩
   rw [← Equiv.sum_comp eSplit.symm]; simp_rw [spt]
   have hfac1 := pPKAll hW hpQ hpW hpU hpX hpXr hpV w0 x0 y0 u0 xr0 yr0 hn hq
   have hfac2 := pPKUXrYr hW hpQ hpW hpU hpX hpXr hpV u0 xr0 yr0 hn hq
   refine sc fun ux _ => ?_; rw [ms]
   refine sc fun yr _ => ?_
   dsimp [eSplit]; simp_rw [hfac1, hfac2]
   calc ∑ b : Fin n → Wa × X × Y, pP KUx q ux * pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * pP KWxy (fun i => (q i, (ux i).1, (ux i).2, yr i)) b * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S) = (pP KUx q ux * (pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S))) * ∑ b : Fin n → Wa × X × Y, pP KWxy (fun i => (q i, (ux i).1, (ux i).2, yr i)) b := by rw [ms]; refine sc fun b _ => by ring
     _ = pP KUx q ux * (pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S)) := by rw [pP_s1 hKWx, mul_one]
 rw [hcl]
 have hK_Yr_m : ∀ s yr', K_Yr s yr' = ∑ v' : V, KVYr s (v', yr') := by
   intro s yr'
   have hP_eq : push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) s =
       push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) s := by
     rw [pc, pc]; rfl
   by_cases h0 : P2 s = 0
   · have h0a : push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) s = 0 := by
       rw [pc]; exact h0
     have h0b : push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) s = 0 := by
       rw [hP_eq]; exact h0a
     unfold K_Yr KVYr cK; simp only [h0a, h0b, ite_true]
     by_cases hyr : yr' = yr0
     · subst hyr; rw [sum_eq_single v0]
       · simp
       · intro v' _ hv'; simp [hv']
       · exact nu
     · simp [hyr]
   · suffices hmul : P2 s * K_Yr s yr' = P2 s * ∑ v' : V, KVYr s (v', yr') from mul_left_cancel₀ h0 hmul
     rw [ms]
     have hL : P2 s * K_Yr s yr' = push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J (s, yr') := by
       have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
       rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     have hR : ∀ v' : V, P2 s * KVYr s (v', yr') = push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J (s, (v', yr')) := by
       intro v'
       have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
       rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     rw [hL]; simp_rw [hR]; unfold push; rw [scc]
     refine sc fun t _ => ?_
     by_cases ht : ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1) = (s, yr')
     · rw [if_pos ht, sum_eq_single t.2.2.2.2.2.2.2]
       · simp only [Prod.mk.injEq] at ht; rcases ht with ⟨h1, h2⟩; simp [h1, h2]
       · intro v' _ hv'; simp [hv'.symm]
       · exact nu
     · rw [if_neg ht]; exact (sz0 fun v' => if_neg fun h => ht (by
         simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)).symm
 have hKV'_m : ∀ s v', KV' s v' = ∑ yr' : Yr, KVYr s (v', yr') := by
   intro ⟨q0, u', xr'⟩ v'
   by_cases h0 : P2 (q0, u', xr') = 0
   · have h0a : push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) (u', xr', q0) = 0 := by
       rw [pc, ← h0]; unfold P2 push
       refine sc fun t _ => ?_
       dsimp only [Function.comp_def]
       by_cases h1 : (t.2.2.1, t.2.2.2.2.1, t.1) = (u', xr', q0)
       · have h2 : (t.1, t.2.2.1, t.2.2.2.2.1) = (q0, u', xr') := by
           simp only [Prod.mk.injEq] at h1 ⊢; exact ⟨h1.2.2, h1.1, h1.2.1⟩
         rw [if_pos h1, if_pos h2]
       · have h2 : (t.1, t.2.2.1, t.2.2.2.2.1) ≠ (q0, u', xr') := fun h => h1 (by
           simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.2.2, h.1⟩)
         rw [if_neg h1, if_neg h2]
     have h0b : push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) (q0, u', xr') = 0 := by
       rw [pc]; exact h0
     unfold KV' KV KVYr cK; simp only [h0a, h0b, ite_true]
     by_cases hv : v' = v0
     · subst hv; rw [sum_eq_single yr0]
       · simp
       · intro yr' _ hyr'; simp [hyr']
       · exact nu
     · simp [hv]
   · suffices hmul : P2 (q0, u', xr') * KV' (q0, u', xr') v' = P2 (q0, u', xr') * ∑ yr' : Yr, KVYr (q0, u', xr') (v', yr') from mul_left_cancel₀ h0 hmul
     rw [ms]
     have hL : P2 (q0, u', xr') * KV' (q0, u', xr') v' =
         push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J ((u', xr', q0), v') := by
       have hp : P2 (q0, u', xr') = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) (u', xr', q0) := by
         rw [pc]; unfold P2 push
         refine sc fun t _ => ?_
         dsimp only [Function.comp_def]
         by_cases h1 : (t.1, t.2.2.1, t.2.2.2.2.1) = (q0, u', xr')
         · have h2 : (t.2.2.1, t.2.2.2.2.1, t.1) = (u', xr', q0) := by
             simp only [Prod.mk.injEq] at h1 ⊢; exact ⟨h1.2.1, h1.2.2, h1.1⟩
           rw [if_pos h1, if_pos h2]
         · have h2 : (t.2.2.1, t.2.2.2.2.1, t.1) ≠ (u', xr', q0) := fun h => h1 (by
             simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.2, h.1, h.2.1⟩)
           rw [if_neg h1, if_neg h2]
       dsimp [KV']; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     have hR : ∀ yr' : Yr, P2 (q0, u', xr') * KVYr (q0, u', xr') (v', yr') =
         push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J ((q0, u', xr'), (v', yr')) := by
       intro yr'
       have hp : P2 (q0, u', xr') = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) (q0, u', xr') := by rw [pc]; rfl
       rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     rw [hL]; simp_rw [hR]; unfold push; rw [scc]
     refine sc fun t _ => ?_
     by_cases ht : ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2) = ((u', xr', q0), v')
     · rw [if_pos ht, sum_eq_single t.2.2.2.2.2.2.1]
       · simp only [Prod.mk.injEq] at ht; simp [ht]
       · intro yr' _ hyr'; simp [hyr'.symm]
       · exact nu
     · rw [if_neg ht]; exact (sz0 fun yr' => if_neg fun h => ht (by
         simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1.2.1, h.1.2.2, h.1.1⟩, h.2.1⟩)).symm
 have hP_QUXr_eq : (fun p : Q × U × Xr => pQ p.1 * KUx p.1 p.2) = P2 := by
   ext ⟨q0, u', xr'⟩
   have hPQ : push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J = pQ := by
     ext q1; unfold push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q1]
     · simp_rw [ite_true, ← ms, hpV.2, mul_one]
       have hW1 : ∀ x'' xr'', ∑ y : Y, ∑ yr' : Yr, W (x'', xr'') (y, yr') = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
       simp_rw [← ms]; simp_rw [hW1, mul_one]
       simp_rw [← ms, hpXr.2, mul_one]
       simp_rw [← ms, hpX.2, mul_one]
       simp_rw [← ms, hpU.2, mul_one]
       simp_rw [← ms, hpW.2, mul_one]
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   have hp : pQ q0 = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.2.1, t.2.2.2.2.1))) J) q0 := by rw [pc]; exact (congrFun hPQ q0).symm
   change pQ q0 * KUx q0 (u', xr') = P2 (q0, u', xr')
   rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hP_VYr_eq : ∀ (ux : Fin n → U × Xr) (yr : Fn n Yr) (v : Fn n V), STyp (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) δ₂ (fun i => ((q i, (ux i).1, (ux i).2), (v i, yr i))) ↔ STyp P3 δ₂ (fun i => (q i, (ux i).1, (ux i).2, yr i, v i)) := by
   intro ux yr v
   let e5 : ((Q × U × Xr) × V × Yr) ≃ (Q × U × Xr × Yr × V) :=
     ⟨fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2.2, p.2.1), fun p => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.2, p.2.2.2.1)), fun _ => rfl, fun _ => rfl⟩
   have hlaw : (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) =
       push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J := by
     ext ⟨s, vy⟩
     have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
     change P2 s * KVYr s vy = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
   constructor
   · intro h
     have hpush := styp_push e5 h
     have heq : push e5 (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) = P3 := by rw [hlaw, pc]; rfl
     rw [heq] at hpush; exact hpush
   · intro h
     have hpush := styp_push e5.symm h
     have heq : push e5.symm P3 = (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) := by rw [hlaw]; dsimp [P3]; rw [pc]; rfl
     rw [heq] at hpush; exact hpush
 let E_exp : ℝ := Real.exp (-((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 K_Yr - (1 - δ₂) * cE P2 KVYr)))
 have hpt : ∀ ux : Fin n → U × Xr, pP KUx q ux * ∑ yr : Fn n Yr, pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S) ≤ (if STyp P2 δ₁ (fun i => (q i, (ux i).1, (ux i).2)) then 0 else pP KUx q ux) + pP KUx q ux * ((C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp) := by
   intro ux
   have hnn_ux : 0 ≤ pP KUx q ux := pP_nn hKUx.1 _ _
   by_cases hux : STyp P2 δ₁ (fun i => (q i, (ux i).1, (ux i).2))
   · simp only [hux, ite_true, zero_add]
     refine ml ?_ hnn_ux
     have hcov := st_cov hP2.1 hKV' hKVr hK_Yr_m hKV'_m hn hδ₂_nn (fun i => (q i, (ux i).1, (ux i).2)) (K * S)
     have hmiss_eq : ∀ yr : Fn n Yr, pM (fun i => (ux i).1) (fun i => (ux i).2) yr = ∑ v : Fn n V, if STyp (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) δ₂ (fun i => ((q i, (ux i).1, (ux i).2), (v i, yr i))) then 0 else pP KV' (fun i => (q i, (ux i).1, (ux i).2)) v := fun yr => sc fun v _ => by simp only [hP_VYr_eq ux yr v]; rfl
     simp_rw [hmiss_eq]
     have hch2 := hC2 hn hd1p.le hδ₁_lt hd1p hux
     have hch3 := hC3 hn hd1p.le hδ₁_lt hd1p hux
     dsimp only at hcov
     calc ∑ yr : Fn n Yr, pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (∑ v : Fn n V, if STyp (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) δ₂ (fun i => ((q i, (ux i).1, (ux i).2), (v i, yr i))) then 0 else pP KV' (fun i => (q i, (ux i).1, (ux i).2)) v) ^ (K * S) ≤ (∑ yr : Fn n Yr, if STyp (fun p : (Q × U × Xr) × Yr => P2 p.1 * K_Yr p.1 p.2) δ₂ (fun i => ((q i, (ux i).1, (ux i).2), yr i)) then 0 else pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr) + 2 * (∑ ab : Fin n → V × Yr, if STyp (fun p : (Q × U × Xr) × V × Yr => P2 p.1 * KVYr p.1 p.2) δ₂ (fun i => ((q i, (ux i).1, (ux i).2), ab i)) then 0 else pP KVYr (fun i => (q i, (ux i).1, (ux i).2)) ab) + E_exp := hcov
       _ ≤ C2 / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + 2 * (C3 / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2)) + E_exp := by linarith
       _ = (C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp := by ring
   · simp only [hux, ite_false]
     have hpm_le1 : ∀ yr : Fn n Yr, (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S) ≤ 1 := by
       intro yr; refine pow_le_one₀ (sum_nonneg fun v _ => by split; exact le_rfl; exact pP_nn hKV.1 _ _) ?_
       calc pM (fun i => (ux i).1) (fun i => (ux i).2) yr ≤ ∑ v, pP KV (fun i => ((ux i).1, (ux i).2, q i)) v := sl fun v _ => by split; exact pP_nn hKV.1 _ _; exact le_rfl
         _ = 1 := pP_s1 hKV _
     have hsum_le1 : ∑ yr : Fn n Yr, pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S) ≤ 1 := by
       calc _ ≤ ∑ yr : Fn n Yr, pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * 1 := sl fun yr _ => ml (hpm_le1 yr) (pP_nn hKYr.1 _ _)
         _ = 1 := by simp [pP_s1 hKYr]
     have h1 : pP KUx q ux * _ ≤ pP KUx q ux := (ml hsum_le1 hnn_ux).trans_eq (mul_one _)
     have h2 : 0 ≤ pP KUx q ux * ((C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp) := mn hnn_ux (add_nonneg (div_nonneg (by positivity) (mn (mn (ncn n) (by linarith)) (sq_nonneg _))) (Real.exp_pos _).le)
     linarith
 have hch1 := hC1 hn hd0p.le hδ₀_lt hd0p hq
 rw [← hδ₁_eq, hP_QUXr_eq] at hch1
 calc ∑ ux : Fin n → U × Xr, pP KUx q ux * ∑ yr : Fn n Yr, pP K_Yr (fun i => (q i, (ux i).1, (ux i).2)) yr * (pM (fun i => (ux i).1) (fun i => (ux i).2) yr) ^ (K * S) ≤ ∑ ux : Fin n → U × Xr, ((if STyp P2 δ₁ (fun i => (q i, (ux i).1, (ux i).2)) then 0 else pP KUx q ux) + pP KUx q ux * ((C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp)) := sl fun ux _ => hpt ux
   _ = (∑ ux : Fin n → U × Xr, if STyp P2 δ₁ (fun i => (q i, (ux i).1, (ux i).2)) then 0 else pP KUx q ux) + (∑ ux : Fin n → U × Xr, pP KUx q ux) * ((C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp) := by rw [sum_add_distrib, ← sm]
   _ ≤ C1 / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) + ((C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp) := by rw [pP_s1 hKUx q, one_mul]; linarith
   _ ≤ (C1 + C2 + 2 * C3) / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) + (C1 + C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + E_exp := by
       have hd0 : 0 < (n : ℝ) * (1 - δ₀) * δ₀ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd0p)
       have hd1 : 0 < (n : ℝ) * (1 - δ₁) * δ₁ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd1p)
       have h1 : C1 / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) ≤ (C1 + C2 + 2 * C3) / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) := div_le_div_of_nonneg_right (by linarith) hd0.le
       have h2 : (C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) ≤ (C1 + C2 + 2 * C3) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) := div_le_div_of_nonneg_right (by linarith) hd1.le
       linarith
lemma cK_sm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {P : α × β × γ → ℝ} (hP : iP P) (b0 : β) (c0 : γ) : ∀ a c, cK (push (fun t : α × β × γ => (t.1, t.2.2)) P) c0 a c = ∑ b : β, cK P (b0, c0) a (b, c) := by
 intro a c
 have hfst : push Prod.fst (push (fun t : α × β × γ => (t.1, t.2.2)) P) a = push Prod.fst P a := by rw [pc]; rfl
 by_cases h0 : push Prod.fst P a = 0
 · have h0' : push Prod.fst (push (fun t : α × β × γ => (t.1, t.2.2)) P) a = 0 := by rw [hfst]; exact h0
   unfold cK; simp only [h0, h0', ite_true]
   by_cases hc : c = c0
   · subst hc; rw [sum_eq_single b0]
     · simp
     · intro b _ hb; simp [hb]
     · exact nu
   · simp [hc]
 · suffices hmul : push Prod.fst P a * cK (push (fun t : α × β × γ => (t.1, t.2.2)) P) c0 a c =
       push Prod.fst P a * ∑ b : β, cK P (b0, c0) a (b, c) from mul_left_cancel₀ h0 hmul
   rw [ms]
   have hL : push Prod.fst P a * cK (push (fun t : α × β × γ => (t.1, t.2.2)) P) c0 a c =
       push (fun t : α × β × γ => (t.1, t.2.2)) P (a, c) := by
     rw [← hfst]; exact mcK (pPmf _ hP) c0 a c
   have hR : ∀ b : β, push Prod.fst P a * cK P (b0, c0) a (b, c) = P (a, (b, c)) := fun b => mcK hP (b0, c0) a (b, c)
   rw [hL]; simp_rw [hR]; unfold push; rw [spt, sum_eq_single a]
   · rw [spt]; refine sc fun b _ => ?_
     rw [sum_eq_single c]
     · simp
     · intro c' _ hc'; simp [hc']
     · exact nu
   · intro a' _ ha'; exact sz0 fun _ => by simp [ha']
   · exact nu
lemma eE2 {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (u0 : U) (yr0 : Yr) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (w : Fn n Wa) (xr : Fn n Xr) (yr : Fn n Yr) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let Pc := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1)) J
   let K_U : (Q × Wa × Xr) → U → ℝ := fun s a => pU (s.2.1, s.1) a
   let K_Yr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   let KUYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, yr0)
   let P4 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1, t.2.2.1, t.2.2.2.2.2.2.1)) J
   let P5 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1)) J
   STyp P5 δ (fun i => (q i, w i, xr i, yr i)) →
   ∑ u', pP pU (fun i => (w i, q i)) u' * (if STyp P4 δ (fun i => (q i, w i, xr i, u' i, yr i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cE Pc K_U + (1 - δ) * cE Pc K_Yr - (1 + δ) * cE Pc KUYr)) := by
 intro J Pc K_U K_Yr KUYr P4 P5 hyr
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPc : iP Pc := pPmf _ hJ
 have hK_U : iK K_U := ⟨fun _ _ => hpU.1 _ _, fun _ => hpU.2 _⟩
 have hK_UYr : iK KUYr := cK_K (pPmf _ hJ) (u0, yr0)
 have hKB : ∀ s yr', K_Yr s yr' = ∑ u' : U, KUYr s (u', yr') := by
   intro s yr'
   have h := cK_sm (pPmf (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) hJ) u0 yr0 s yr'
   rw [pc] at h; exact h
 have hlaw_Yr : (fun p : (Q × Wa × Xr) × Yr => Pc p.1 * K_Yr p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J := by
   ext ⟨s, yr'⟩
   have hp : Pc s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
   change Pc s * K_Yr s yr' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hlaw_UYr : (fun p : (Q × Wa × Xr) × U × Yr => Pc p.1 * KUYr p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J := by
   ext ⟨s, uyr⟩
   have hp : Pc s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
   change Pc s * KUYr s uyr = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hlaw_U : (fun p : (Q × Wa × Xr) × U => Pc p.1 * K_U p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.1)) J := by
   ext ⟨⟨q0, w', xr'⟩, u'⟩
   have h1 : Pc (q0, w', xr') = pQ q0 * pW q0 w' * pXr (w', q0) xr' := by
     unfold Pc push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · rw [sum_eq_single w']
       · have h2 : ∀ u'' : U, ∑ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if (q0, w', xr'') = (q0, w', xr') then pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u'', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u'' * pXr (w', q0) xr' := by
           intro u''
           have h3 : ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if (q0, w', xr'') = (q0, w', xr') then pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u'', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' := by
             intro x''; rw [sum_eq_single xr']
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]
               have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
               simp_rw [← ms]; rw [hW1, mul_one]
             · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
             · exact nu
           simp_rw [h3]
           calc ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pU (w', q0) u'' * pXr (w', q0) xr') * ∑ x'' : X, pX (u'', q0) x'' := by rw [ms]; refine sc fun _ _ => by ring
             _ = pQ q0 * pW q0 w' * pU (w', q0) u'' * pXr (w', q0) xr' := by rw [hpX.2, mul_one]
         simp_rw [h2]
         calc ∑ u'' : U, pQ q0 * pW q0 w' * pU (w', q0) u'' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pXr (w', q0) xr') * ∑ u'' : U, pU (w', q0) u'' := by rw [ms]; refine sc fun _ _ => by ring
           _ = pQ q0 * pW q0 w' * pXr (w', q0) xr' := by rw [hpU.2, mul_one]
       · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   dsimp [K_U]; rw [h1]; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · rw [sum_eq_single w']
     · rw [sum_eq_single u']
       · have h3 : ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if ((q0, w', xr''), u') = ((q0, w', xr'), u') then pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' := by
           intro x''; rw [sum_eq_single xr']
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
             simp_rw [← ms]; rw [hW1, mul_one]
           · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
           · exact nu
         simp_rw [h3]
         calc pQ q0 * pW q0 w' * pXr (w', q0) xr' * pU (w', q0) u' = (pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr') * ∑ x'' : X, pX (u', q0) x'' := by rw [hpX.2, mul_one]; ring
           _ = ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' := by rw [ms]; refine sc fun _ _ => by ring
       · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
       · exact nu
     · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hb : STyp (fun p : (Q × Wa × Xr) × Yr => Pc p.1 * K_Yr p.1 p.2) δ (fun i => ((q i, w i, xr i), yr i)) := by
   have hpush := styp_push (fun p : Q × Wa × Xr × Yr => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) hyr
   have heq : push (fun p : Q × Wa × Xr × Yr => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) P5 = (fun p : (Q × Wa × Xr) × Yr => Pc p.1 * K_Yr p.1 p.2) := by
     rw [hlaw_Yr]; dsimp [P5]; rw [pc]; rfl
   rw [heq] at hpush; exact hpush
 have hpk := st_pu hPc.1 hK_U hK_UYr hKB hn hδ (fun i => (q i, w i, xr i)) hb (cA := cE Pc K_U) (fun u' hab => by
     have hpush := styp_push (fun p : (Q × Wa × Xr) × U × Yr => (p.1, p.2.1)) hab
     have heq : push (fun p : (Q × Wa × Xr) × U × Yr => (p.1, p.2.1)) (fun p : (Q × Wa × Xr) × U × Yr => Pc p.1 * KUYr p.1 p.2) = (fun p : (Q × Wa × Xr) × U => Pc p.1 * K_U p.1 p.2) := by
       rw [hlaw_UYr, hlaw_U, pc]; rfl
     rw [heq] at hpush
     exact (st_pb hPc.1 hK_U hn hδ hpush).2)
 refine le_trans (sl fun u' _ => ?_) hpk
 by_cases hst : STyp P4 δ (fun i => (q i, w i, xr i, u' i, yr i))
 · have hpush := styp_push (fun p : Q × Wa × Xr × U × Yr => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, p.2.2.2.2))) hst
   have heq : push (fun p : Q × Wa × Xr × U × Yr => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, p.2.2.2.2))) P4 = (fun p : (Q × Wa × Xr) × U × Yr => Pc p.1 * KUYr p.1 p.2) := by
     rw [hlaw_UYr]; dsimp [P4]; rw [pc]; rfl
   rw [heq] at hpush
   simp only [hst, hpush, ite_true, mul_one]; exact le_rfl
 · simp only [hst, ite_false, mul_zero]
   split_ifs <;> [exact pP_nn hK_U.1 _ _; exact le_rfl]
lemma eE5 {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (xr0 : Xr) (y0 : Y) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (w : Fn n Wa) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let Pe := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1)) J
   let K_Xr : (Q × Wa) → Xr → ℝ := fun s a => pXr (s.2, s.1) a
   let K_Y := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J) y0
   let KXrY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J) (xr0, y0)
   let P6 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) J
   let Pf := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.2.1)) J
   STyp Pf δ (fun i => (q i, w i, y i)) →
   ∑ xr', pP pXr (fun i => (w i, q i)) xr' * (if STyp P6 δ (fun i => (q i, w i, xr' i, y i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cE Pe K_Xr + (1 - δ) * cE Pe K_Y - (1 + δ) * cE Pe KXrY)) := by
 intro J Pe K_Xr K_Y KXrY P6 Pf hy
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPe : iP Pe := pPmf _ hJ
 have hK_Xr : iK K_Xr := ⟨fun _ _ => hpXr.1 _ _, fun _ => hpXr.2 _⟩
 have hK_XrY : iK KXrY := cK_K (pPmf _ hJ) (xr0, y0)
 have hKB : ∀ s y', K_Y s y' = ∑ xr' : Xr, KXrY s (xr', y') := by
   intro s y'
   have h := cK_sm (pPmf (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) hJ) xr0 y0 s y'
   rw [pc] at h; exact h
 have hlaw_Y : (fun p : (Q × Wa) × Y => Pe p.1 * K_Y p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J := by
   ext ⟨s, y'⟩
   have hp : Pe s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
   change Pe s * K_Y s y' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hlaw_XrY : (fun p : (Q × Wa) × Xr × Y => Pe p.1 * KXrY p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J := by
   ext ⟨s, xry⟩
   have hp : Pe s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
   change Pe s * KXrY s xry = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hlaw_Xr : (fun p : (Q × Wa) × Xr => Pe p.1 * K_Xr p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.1)) J := by
   ext ⟨⟨q0, w'⟩, xr'⟩
   have h1 : Pe (q0, w') = pQ q0 * pW q0 w' := by
     unfold Pe push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · rw [sum_eq_single w']
       · simp_rw [ite_true, ← ms, hpV.2, mul_one]
         have hW1 : ∀ x'' xr'', ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr'') (y'', yr'') = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
         simp_rw [← ms]; simp_rw [hW1, mul_one]
         simp_rw [← ms, hpXr.2, mul_one]
         simp_rw [← ms, hpX.2, mul_one]
         simp_rw [← ms, hpU.2, mul_one]
       · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   dsimp [K_Xr]; rw [h1]; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · rw [sum_eq_single w']
     · have h2 : ∀ u'' : U, ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if ((q0, w'), xr'') = ((q0, w'), xr') then pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u'', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' := by
         intro u'' x''; rw [sum_eq_single xr']
         · simp_rw [ite_true, ← ms, hpV.2, mul_one]
           have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
           simp_rw [← ms]; rw [hW1, mul_one]
         · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
         · exact nu
       simp_rw [h2]
       calc pQ q0 * pW q0 w' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pXr (w', q0) xr') * ∑ u'' : U, pU (w', q0) u'' * ∑ x'' : X, pX (u'', q0) x'' := by simp_rw [hpX.2, mul_one, hpU.2, mul_one]
         _ = ∑ u'' : U, ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' := by simp_rw [ms]; refine sc fun _ _ => sc fun _ _ => by ring
     · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
     · exact nu
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hb : STyp (fun p : (Q × Wa) × Y => Pe p.1 * K_Y p.1 p.2) δ (fun i => ((q i, w i), y i)) := by
   have hpush := styp_push (fun p : Q × Wa × Y => ((p.1, p.2.1), p.2.2)) hy
   have heq : push (fun p : Q × Wa × Y => ((p.1, p.2.1), p.2.2)) Pf = (fun p : (Q × Wa) × Y => Pe p.1 * K_Y p.1 p.2) := by
     rw [hlaw_Y]; dsimp [Pf]; rw [pc]; rfl
   rw [heq] at hpush; exact hpush
 have hpk := st_pu hPe.1 hK_Xr hK_XrY hKB hn hδ (fun i => (q i, w i)) hb (cA := cE Pe K_Xr) (fun xr' hab => by
     have hpush := styp_push (fun p : (Q × Wa) × Xr × Y => (p.1, p.2.1)) hab
     have heq : push (fun p : (Q × Wa) × Xr × Y => (p.1, p.2.1)) (fun p : (Q × Wa) × Xr × Y => Pe p.1 * KXrY p.1 p.2) = (fun p : (Q × Wa) × Xr => Pe p.1 * K_Xr p.1 p.2) := by
       rw [hlaw_XrY, hlaw_Xr, pc]; rfl
     rw [heq] at hpush
     exact (st_pb hPe.1 hK_Xr hn hδ hpush).2)
 refine le_trans (sl fun xr' _ => ?_) hpk
 by_cases hst : STyp P6 δ (fun i => (q i, w i, xr' i, y i))
 · have hpush := styp_push (fun p : Q × Wa × Xr × Y => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) hst
   have heq : push (fun p : Q × Wa × Xr × Y => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) P6 = (fun p : (Q × Wa) × Xr × Y => Pe p.1 * KXrY p.1 p.2) := by
     rw [hlaw_XrY]; dsimp [P6]; rw [pc]; rfl
   rw [heq] at hpush
   simp only [hst, hpush, ite_true, mul_one]; exact le_rfl
 · simp only [hst, ite_false, mul_zero]
   split_ifs <;> [exact pP_nn hK_Xr.1 _ _; exact le_rfl]
lemma eE7as {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (x0 : X) (v0 : V) (y0 : Y) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (u : Fn n U) (xr : Fn n Xr) (v : Fn n V) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let K_X : (Q × U × Xr) → X → ℝ := fun s a => pX (s.2.1, s.1) a
   let K_VY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J) (v0, y0)
   let KXVY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J) (x0, (v0, y0))
   let P8 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   let P9 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)) J
   STyp P9 δ (fun i => (q i, u i, xr i, v i, y i)) →
   ∑ x', pP pX (fun i => (u i, q i)) x' * (if STyp P8 δ (fun i => (q i, u i, xr i, x' i, y i, v i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cE P2 K_X + (1 - δ) * cE P2 K_VY - (1 + δ) * cE P2 KXVY)) := by
 intro J P2 K_X K_VY KXVY P8 P9 hvy
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hP2 : iP P2 := pPmf _ hJ
 have hK_X : iK K_X := ⟨fun _ _ => hpX.1 _ _, fun _ => hpX.2 _⟩
 have hK_XVY : iK KXVY := cK_K (pPmf _ hJ) (x0, (v0, y0))
 have hKB : ∀ s vy, K_VY s vy = ∑ x' : X, KXVY s (x', vy) := by
   intro s vy
   have h := cK_sm (pPmf (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) hJ) x0 (v0, y0) s vy
   rw [pc] at h; exact h
 have hlaw_VY : (fun p : (Q × U × Xr) × V × Y => P2 p.1 * K_VY p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J := by
   ext ⟨s, vy⟩
   have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
   change P2 s * K_VY s vy = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hlaw_XVY : (fun p : (Q × U × Xr) × X × V × Y => P2 p.1 * KXVY p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J := by
   ext ⟨s, xvy⟩
   have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J) s := by rw [pc]; rfl
   change P2 s * KXVY s xvy = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hlaw_X : (fun p : (Q × U × Xr) × X => P2 p.1 * K_X p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J := by
   ext ⟨⟨q0, u', xr'⟩, x'⟩
   have hL : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J ((q0, u', xr'), x') = (∑ w' : Wa, pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr') * pX (u', q0) x' := by
     unfold push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · rw [sm]; refine sc fun w' _ => ?_
       rw [sum_eq_single u']
       · rw [sum_eq_single x']
         · rw [sum_eq_single xr']
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x', xr')
             simp_rw [← ms]; rw [hW1, mul_one]; ring
           · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
           · exact nu
         · intro x'' _ hx''; exact sz4 fun _ _ _ _ =>by simp [hx'']
         · exact nu
       · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   have hR : P2 (q0, u', xr') = ∑ w' : Wa, pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr' := by
     unfold P2 push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · refine sc fun w' _ => ?_
       rw [sum_eq_single u']
       · have h1 : ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if (q0, u', xr'') = (q0, u', xr') then pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' := by
           intro x''; rw [sum_eq_single xr']
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
             simp_rw [← ms]; rw [hW1, mul_one]
           · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
           · exact nu
         simp_rw [h1]
         calc ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr') * ∑ x'' : X, pX (u', q0) x'' := by rw [ms]; refine sc fun _ _ => by ring
           _ = pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr' := by rw [hpX.2, mul_one]
       · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   dsimp [K_X]; rw [hL, hR]
 have hb : STyp (fun p : (Q × U × Xr) × V × Y => P2 p.1 * K_VY p.1 p.2) δ (fun i => ((q i, u i, xr i), (v i, y i))) := by
   have hpush := styp_push (fun p : Q × U × Xr × V × Y => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, p.2.2.2.2))) hvy
   have heq : push (fun p : Q × U × Xr × V × Y => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, p.2.2.2.2))) P9 = (fun p : (Q × U × Xr) × V × Y => P2 p.1 * K_VY p.1 p.2) := by
     rw [hlaw_VY]; dsimp [P9]; rw [pc]; rfl
   rw [heq] at hpush; exact hpush
 have hpk := st_pu hP2.1 hK_X hK_XVY hKB hn hδ (fun i => (q i, u i, xr i)) hb (cA := cE P2 K_X) (fun x' hab => by
     have hpush := styp_push (fun p : (Q × U × Xr) × X × V × Y => (p.1, p.2.1)) hab
     have heq : push (fun p : (Q × U × Xr) × X × V × Y => (p.1, p.2.1)) (fun p : (Q × U × Xr) × X × V × Y => P2 p.1 * KXVY p.1 p.2) = (fun p : (Q × U × Xr) × X => P2 p.1 * K_X p.1 p.2) := by
       rw [hlaw_XVY, hlaw_X, pc]; rfl
     rw [heq] at hpush
     exact (st_pb hP2.1 hK_X hn hδ hpush).2)
 refine le_trans (sl fun x' _ => ?_) hpk
 by_cases hst : STyp P8 δ (fun i => (q i, u i, xr i, x' i, y i, v i))
 · have hpush := styp_push (fun p : Q × U × Xr × X × Y × V => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, (p.2.2.2.2.2, p.2.2.2.2.1)))) hst
   have heq : push (fun p : Q × U × Xr × X × Y × V => ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, (p.2.2.2.2.2, p.2.2.2.2.1)))) P8 = (fun p : (Q × U × Xr) × X × V × Y => P2 p.1 * KXVY p.1 p.2) := by
     rw [hlaw_XVY]; dsimp [P8]; rw [pc]; rfl
   rw [heq] at hpush
   simp only [hst, hpush, ite_true, mul_one]; exact le_rfl
 · simp only [hst, ite_false, mul_zero]
   split_ifs <;> [exact pP_nn hK_X.1 _ _; exact le_rfl]
lemma eE6 {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) (xr0 : Xr) (w0 : Wa) (u0 : U) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Kc1 : Q → (Wa × U × X × Xr × V) → ℝ := fun q0 s => pW q0 s.1 * pU (s.1, q0) s.2.1 * pX (s.2.1, q0) s.2.2.1 * pXr (s.1, q0) s.2.2.2.1 * KV (s.2.1, s.2.2.2.1, q0) s.2.2.2.2
   let K_Y1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) y0
   let K_J1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((w0, u0, x0, xr0, v0), y0)
   let P7 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   let Pg := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J
   STyp Pg δ (fun i => (q i, y i)) →
   ∑ w' : Fn n Wa, pP pW q w' * ∑ xr', pP pXr (fun i => (w' i, q i)) xr' * ∑ u', pP pU (fun i => (w' i, q i)) u' * ∑ x', pP pX (fun i => (u' i, q i)) x' * ∑ v', pP KV (fun i => (u' i, xr' i, q i)) v' * (if STyp P7 δ (fun i => (q i, w' i, u' i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cE pQ Kc1 + (1 - δ) * cE pQ K_Y1 - (1 + δ) * cE pQ K_J1)) := by
 intro J KV Kc1 K_Y1 K_J1 P7 Pg hy
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 have hKc1 : iK Kc1 := by
   refine ⟨fun q0 s => mn (mn (mn (mn (hpW.1 _ _) (hpU.1 _ _)) (hpX.1 _ _)) (hpXr.1 _ _)) (hKV.1 _ _), fun q0 => ?_⟩
   dsimp [Kc1]; simp_rw [spt]
   simp_rw [← ms, hKV.2, mul_one]; simp_rw [← ms, hpXr.2, mul_one]
   simp_rw [← ms, hpX.2, mul_one]; simp_rw [← ms, hpU.2, mul_one]; exact hpW.2 q0
 have hKJ1 : iK K_J1 := cK_K (pPmf _ hJ) _
 have hKB : ∀ q0 y', K_Y1 q0 y' = ∑ s : Wa × U × X × Xr × V, K_J1 q0 (s, y') := by
   intro q0 y'
   have h := cK_sm (pPmf (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) hJ) (w0, u0, x0, xr0, v0) y0 q0 y'
   rw [pc] at h; exact h
 have hPQ : push (fun t : T8 Q Wa U X Xr Y Yr V => t.1) J = pQ := by
   ext q0; unfold push J thm7Joint; simp_rw [spt]
   rw [sum_eq_single q0]
   · simp_rw [ite_true, ← ms, hpV.2, mul_one]
     have hW1 : ∀ x'' xr'', ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr'') (y'', yr'') = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
     simp_rw [← ms]; simp_rw [hW1, mul_one]
     simp_rw [← ms, hpXr.2, mul_one]; simp_rw [← ms, hpX.2, mul_one]
     simp_rw [← ms, hpU.2, mul_one]; simp_rw [← ms, hpW.2, mul_one]
   · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
   · exact nu
 have hY1 : (fun p : Q × Y => pQ p.1 * K_Y1 p.1 p.2) = Pg := by
   ext ⟨q0, y'⟩
   have hp : pQ q0 = push Prod.fst Pg q0 := by rw [pc]; exact (congrFun hPQ q0).symm
   change pQ q0 * K_Y1 q0 y' = Pg (q0, y'); rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hJ1 : (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨q0, s⟩
   have hp : pQ q0 = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) q0 := by
     rw [pc]; exact (congrFun hPQ q0).symm
   change pQ q0 * K_J1 q0 s = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hb : STyp (fun p : Q × Y => pQ p.1 * K_Y1 p.1 p.2) δ (fun i => (q i, y i)) := by rw [hY1]; exact hy
 have hpk := st_pu hpQ.1 hKc1 hKJ1 hKB hn hδ q hb (cA := cE pQ Kc1) (fun s hs => pPK1 hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 xr0 w0 u0 hn hδ q (fun i => (s i).1) (fun i => (s i).2.1) (fun i => (s i).2.2.1) (fun i => (s i).2.2.2.1) (fun i => (s i).2.2.2.2) y hs)
 let e5 : (Fin n → Wa × U × X × Xr × V) ≃ (Fn n Wa) × (Fn n Xr) × (Fn n U) × (Fn n X) × (Fn n V) :=
   ⟨fun s => (fun i => (s i).1, fun i => (s i).2.2.2.1, fun i => (s i).2.1, fun i => (s i).2.2.1, fun i => (s i).2.2.2.2), fun p i => (p.1 i, p.2.2.1 i, p.2.2.2.1 i, p.2.1 i, p.2.2.2.2 i), fun _ => rfl, fun _ => rfl⟩
 have hcl : ∑ w' : Fn n Wa, pP pW q w' * ∑ xr', pP pXr (fun i => (w' i, q i)) xr' * ∑ u', pP pU (fun i => (w' i, q i)) u' * ∑ x', pP pX (fun i => (u' i, q i)) x' * ∑ v', pP KV (fun i => (u' i, xr' i, q i)) v' * (if STyp P7 δ (fun i => (q i, w' i, u' i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0) = ∑ s : Fin n → Wa × U × X × Xr × V, if STyp P7 δ (fun i => (q i, (s i).1, (s i).2.1, (s i).2.2.1, (s i).2.2.2.1, y i, (s i).2.2.2.2)) then pP Kc1 q s else 0 := by
   symm; rw [← Equiv.sum_comp e5.symm]; simp_rw [spt]; symm
   simp_rw [ms]
   refine sc fun w' _ => sc fun xr' _ => sc fun u' _ => sc fun x' _ => sc fun v' _ => ?_
   dsimp [e5]
   have hprod : pP pW q w' * pP pXr (fun i => (w' i, q i)) xr' * pP pU (fun i => (w' i, q i)) u' * pP pX (fun i => (u' i, q i)) x' * pP KV (fun i => (u' i, xr' i, q i)) v' = pP Kc1 q (fun i => (w' i, u' i, x' i, xr' i, v' i)) := by
     unfold pP Kc1; simp_rw [← prod_mul_distrib]
     refine Finset.prod_congr rfl fun i _ => by ring
   split_ifs <;> [linarith [hprod]; ring]
 rw [hcl]
 refine le_trans (sl fun s _ => ?_) hpk
 by_cases hst : STyp P7 δ (fun i => (q i, (s i).1, (s i).2.1, (s i).2.2.1, (s i).2.2.2.1, y i, (s i).2.2.2.2))
 · have hpush := styp_push (fun p : Q × Wa × U × X × Xr × Y × V => (p.1, ((p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2), p.2.2.2.2.2.1))) hst
   have heq : push (fun p : Q × Wa × U × X × Xr × Y × V => (p.1, ((p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2), p.2.2.2.2.2.1))) P7 = (fun p : Q × (Wa × U × X × Xr × V) × Y => pQ p.1 * K_J1 p.1 p.2) := by
     rw [hJ1]; dsimp [P7]; rw [pc]; rfl
   rw [heq] at hpush; simp only [hst, hpush, ite_true, le_rfl]
 · simp only [hst, ite_false]; split_ifs <;> [exact pP_nn hKc1.1 _ _; exact le_rfl]
lemma eE7ad {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (u : Fn n U) (xr : Fn n Xr) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let Kc2 : (Q × U × Xr) → (X × V) → ℝ := fun s xv => pX (s.2.1, s.1) xv.1 * KV (s.2.1, s.2.2, s.1) xv.2
   let KY2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) y0
   let KJ2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, v0), y0)
   let P8 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   let Pa := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) J
   STyp Pa δ (fun i => (q i, u i, xr i, y i)) →
   ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ v', pP KV (fun i => (u i, xr i, q i)) v' * (if STyp P8 δ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cE P2 Kc2 + (1 - δ) * cE P2 KY2 - (1 + δ) * cE P2 KJ2)) := by
 intro J KV P2 Kc2 KY2 KJ2 P8 Pa hy
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hP2 : iP P2 := pPmf _ hJ
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 have hKc2 : iK Kc2 := by
   refine ⟨fun s xv => mn (hpX.1 _ _) (hKV.1 _ _), fun s => ?_⟩
   dsimp [Kc2]; rw [spt]; simp_rw [← ms, hKV.2, mul_one, hpX.2]
 have hKJ2 : iK KJ2 := cK_K (pPmf _ hJ) _
 have hKB : ∀ s y', KY2 s y' = ∑ xv : X × V, KJ2 s (xv, y') := by
   intro s y'
   have h := cK_sm (pPmf (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) hJ) (x0, v0) y0 s y'
   rw [pc] at h; exact h
 have hY2 : (fun p : (Q × U × Xr) × Y => P2 p.1 * KY2 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J := by
   ext ⟨s, y'⟩
   have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
   change P2 s * KY2 s y' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hJ2 : (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨s, p⟩
   have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
   change P2 s * KJ2 s p = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hb : STyp (fun p : (Q × U × Xr) × Y => P2 p.1 * KY2 p.1 p.2) δ (fun i => ((q i, u i, xr i), y i)) := by
   have hpush := styp_push (fun p : Q × U × Xr × Y => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) hy
   have heq : push (fun p : Q × U × Xr × Y => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) Pa = (fun p : (Q × U × Xr) × Y => P2 p.1 * KY2 p.1 p.2) := by
     rw [hY2]; dsimp [Pa]; rw [pc]; rfl
   rw [heq] at hpush; exact hpush
 have hpk := st_pu hP2.1 hKc2 hKJ2 hKB hn hδ (fun i => (q i, u i, xr i)) hb (cA := cE P2 Kc2) (fun xv hxv => pPK2b hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 hn hδ q u xr (fun i => (xv i).1) (fun i => (xv i).2) y hxv)
 let e2 : (Fin n → X × V) ≃ (Fn n X) × (Fn n V) :=
   ⟨fun s => (fun i => (s i).1, fun i => (s i).2), fun p i => (p.1 i, p.2 i), fun _ => rfl, fun _ => rfl⟩
 have hcl : ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ v', pP KV (fun i => (u i, xr i, q i)) v' * (if STyp P8 δ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then (1 : ℝ) else 0) = ∑ xv : Fin n → X × V, if STyp P8 δ (fun i => (q i, u i, xr i, (xv i).1, y i, (xv i).2)) then pP Kc2 (fun i => (q i, u i, xr i)) xv else 0 := by
   rw [← Equiv.sum_comp e2.symm, spt]
   refine sc fun x' _ => ?_; rw [ms]
   refine sc fun v' _ => ?_
   dsimp [e2]
   have hprod : pP pX (fun i => (u i, q i)) x' * pP KV (fun i => (u i, xr i, q i)) v' = pP Kc2 (fun i => (q i, u i, xr i)) (fun i => (x' i, v' i)) := by
     unfold pP Kc2; exact prod_mul_distrib.symm
   split_ifs <;> [linarith [hprod]; ring]
 rw [hcl]
 refine le_trans (sl fun xv _ => ?_) hpk
 by_cases hst : STyp P8 δ (fun i => (q i, u i, xr i, (xv i).1, y i, (xv i).2))
 · have hpush := styp_push (fun p : Q × U × Xr × X × Y × V => ((p.1, p.2.1, p.2.2.1), ((p.2.2.2.1, p.2.2.2.2.2), p.2.2.2.2.1))) hst
   have heq : push (fun p : Q × U × Xr × X × Y × V => ((p.1, p.2.1, p.2.2.1), ((p.2.2.2.1, p.2.2.2.2.2), p.2.2.2.2.1))) P8 = (fun p : (Q × U × Xr) × (X × V) × Y => P2 p.1 * KJ2 p.1 p.2) := by
     rw [hJ2]; dsimp [P8]; rw [pc]; rfl
   rw [heq] at hpush; simp only [hst, hpush, ite_true, le_rfl]
 · simp only [hst, ite_false]; split_ifs <;> [exact pP_nn hKc2.1 _ _; exact le_rfl]
lemma eE7b {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (y0 : Y) (v0 : V) (x0 : X) (xr0 : Xr) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (q : Fn n Q) (w : Fn n Wa) (u : Fn n U) (y : Fn n Y) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Pd := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J
   let Kc3 : (Q × Wa × U) → (X × Xr × V) → ℝ := fun s xxrv => pX (s.2.2, s.1) xxrv.1 * pXr (s.2.1, s.1) xxrv.2.1 * KV (s.2.2, xxrv.2.1, s.1) xxrv.2.2
   let K_Y3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) y0
   let K_J3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, xr0, v0), y0)
   let P7 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
   let Pb := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1, t.2.2.2.2.2.1)) J
   STyp Pb δ (fun i => (q i, w i, u i, y i)) →
   ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ v', pP KV (fun i => (u i, xr' i, q i)) v' * (if STyp P7 δ (fun i => (q i, w i, u i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ) * cE Pd Kc3 + (1 - δ) * cE Pd K_Y3 - (1 + δ) * cE Pd K_J3)) := by
 intro J KV Pd Kc3 K_Y3 K_J3 P7 Pb hy
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPd : iP Pd := pPmf _ hJ
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 have hKc3 : iK Kc3 := by
   refine ⟨fun s a => mn (mn (hpX.1 _ _) (hpXr.1 _ _)) (hKV.1 _ _), fun s => ?_⟩
   dsimp [Kc3]; simp_rw [spt]
   simp_rw [← ms, hKV.2, mul_one]; simp_rw [← ms, hpXr.2, mul_one]; exact hpX.2 _
 have hKJ3 : iK K_J3 := cK_K (pPmf _ hJ) _
 have hKB : ∀ s y', K_Y3 s y' = ∑ a : X × Xr × V, K_J3 s (a, y') := by
   intro s y'
   have h := cK_sm (pPmf (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) hJ) (x0, xr0, v0) y0 s y'
   rw [pc] at h; exact h
 have hY3 : (fun p : (Q × Wa × U) × Y => Pd p.1 * K_Y3 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J := by
   ext ⟨s, y'⟩
   have hp : Pd s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
   change Pd s * K_Y3 s y' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hJ3 : (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) =
     push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J := by
   ext ⟨s, p⟩
   have hp : Pd s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
   change Pd s * K_J3 s p = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
 have hb : STyp (fun p : (Q × Wa × U) × Y => Pd p.1 * K_Y3 p.1 p.2) δ (fun i => ((q i, w i, u i), y i)) := by
   have hpush := styp_push (fun p : Q × Wa × U × Y => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) hy
   have heq : push (fun p : Q × Wa × U × Y => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) Pb = (fun p : (Q × Wa × U) × Y => Pd p.1 * K_Y3 p.1 p.2) := by
     rw [hY3]; dsimp [Pb]; rw [pc]; rfl
   rw [heq] at hpush; exact hpush
 have hpk := st_pu hPd.1 hKc3 hKJ3 hKB hn hδ (fun i => (q i, w i, u i)) hb (cA := cE Pd Kc3) (fun s hs => pPK3 hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 xr0 hn hδ q w u (fun i => (s i).1) (fun i => (s i).2.1) (fun i => (s i).2.2) y hs)
 let e3 : (Fin n → X × Xr × V) ≃ (Fn n Xr) × (Fn n X) × (Fn n V) :=
   ⟨fun s => (fun i => (s i).2.1, fun i => (s i).1, fun i => (s i).2.2), fun p i => (p.2.1 i, p.1 i, p.2.2 i), fun _ => rfl, fun _ => rfl⟩
 have hcl : ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ v', pP KV (fun i => (u i, xr' i, q i)) v' * (if STyp P7 δ (fun i => (q i, w i, u i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0) = ∑ s : Fin n → X × Xr × V, if STyp P7 δ (fun i => (q i, w i, u i, (s i).1, (s i).2.1, y i, (s i).2.2)) then pP Kc3 (fun i => (q i, w i, u i)) s else 0 := by
   symm; rw [← Equiv.sum_comp e3.symm]; simp_rw [spt]; symm
   simp_rw [ms]
   refine sc fun xr' _ => sc fun x' _ => sc fun v' _ => ?_
   dsimp [e3]
   have hprod : pP pXr (fun i => (w i, q i)) xr' * pP pX (fun i => (u i, q i)) x' * pP KV (fun i => (u i, xr' i, q i)) v' = pP Kc3 (fun i => (q i, w i, u i)) (fun i => (x' i, xr' i, v' i)) := by
     unfold pP Kc3; simp_rw [← prod_mul_distrib]
     refine Finset.prod_congr rfl fun i _ => by ring
   split_ifs <;> [linarith [hprod]; ring]
 rw [hcl]
 refine le_trans (sl fun s _ => ?_) hpk
 by_cases hst : STyp P7 δ (fun i => (q i, w i, u i, (s i).1, (s i).2.1, y i, (s i).2.2))
 · have hpush := styp_push (fun p : Q × Wa × U × X × Xr × Y × V => ((p.1, p.2.1, p.2.2.1), ((p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2), p.2.2.2.2.2.1))) hst
   have heq : push (fun p : Q × Wa × U × X × Xr × Y × V => ((p.1, p.2.1, p.2.2.1), ((p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2), p.2.2.2.2.2.1))) P7 = (fun p : (Q × Wa × U) × (X × Xr × V) × Y => Pd p.1 * K_J3 p.1 p.2) := by
     rw [hJ3]; dsimp [P7]; rw [pc]; rfl
   rw [heq] at hpush; simp only [hst, hpush, ite_true, le_rfl]
 · simp only [hst, ite_false]; split_ifs <;> [exact pP_nn hKc3.1 _ _; exact le_rfl]
lemma cE_ac {C A B : Type} [Fintype C] [Fintype A] [Fintype B] {P : C → ℝ} (hP : iP P) {KA : C → A → ℝ} (hKA : iK KA) {KB : C → B → ℝ} (hKB : iK KB) {KAB : C → A × B → ℝ} (hKAB : iK KAB) (Q_all : A × B × C → ℝ) (hA : (fun p : C × A => P p.1 * KA p.1 p.2) = push (fun t : A × B × C => (t.2.2, t.1)) Q_all) (hB : (fun p : C × B => P p.1 * KB p.1 p.2) = push (fun t : A × B × C => (t.2.2, t.2.1)) Q_all) (hAB : (fun p : C × A × B => P p.1 * KAB p.1 p.2) = push (fun t : A × B × C => (t.2.2, (t.1, t.2.1))) Q_all) (hC : P = push (fun t : A × B × C => t.2.2) Q_all) : cE P KA + cE P KB - cE P KAB = cmi Q_all := by
 rw [cE_sub hP hKA, cE_sub hP hKB, cE_sub hP hKAB, hA, hB, hAB, hC]
 unfold cmi
 let eAB : (C × A × B) ≃ (A × B × C) :=
   ⟨fun s => (s.2.1, s.2.2, s.1), fun s => (s.2.2, (s.1, s.2.1)), fun _ => rfl, fun _ => rfl⟩
 have heA : ent (push (fun t : A × B × C => (t.2.2, t.1)) Q_all) = ent (push (fun t : A × B × C => (t.1, t.2.2)) Q_all) := epce Q_all (f := fun t : A × B × C => (t.1, t.2.2)) (g := fun t => (t.2.2, t.1)) (eP A C) fun _ => rfl
 have heB : ent (push (fun t : A × B × C => (t.2.2, t.2.1)) Q_all) = ent (push (fun t : A × B × C => (t.2.1, t.2.2)) Q_all) := epce Q_all (f := fun t : A × B × C => (t.2.1, t.2.2)) (g := fun t => (t.2.2, t.2.1)) (eP B C) fun _ => rfl
 have heAB : ent (push (fun t : A × B × C => (t.2.2, (t.1, t.2.1))) Q_all) = ent Q_all := by
   have h1 : push eAB.symm Q_all = push (fun t : A × B × C => (t.2.2, (t.1, t.2.1))) Q_all := rfl
   rw [← h1, ent_push_equiv]
 rw [heA, heB, heAB]; ring
set_option maxHeartbeats 3000000 in
lemma t7_eo {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (u0 : U) (x0 : X) (xr0 : Xr) (y0 : Y) (yr0 : Yr) (v0 : V) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Pc := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1)) J
   let K_U : (Q × Wa × Xr) → U → ℝ := fun s a => pU (s.2.1, s.1) a
   let KYr2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   let KUYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, yr0)
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let KV' : (Q × U × Xr) → V → ℝ := fun s v => KV (s.2.1, s.2.2, s.1) v
   let KYr3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   let KVYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) (v0, yr0)
   let Pe := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1)) J
   let K_Xr : (Q × Wa) → Xr → ℝ := fun s a => pXr (s.2, s.1) a
   let KY5 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J) y0
   let KXrY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J) (xr0, y0)
   let K_X : (Q × U × Xr) → X → ℝ := fun s a => pX (s.2.1, s.1) a
   let K_VY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J) (v0, y0)
   let KXVY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J) (x0, (v0, y0))
   cE Pc K_U + cE Pc KYr2 - cE Pc KUYr = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) J) ∧ cE P2 KV' + cE P2 KYr3 - cE P2 KVYr = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) ∧ cE Pe K_Xr + cE Pe KY5 - cE Pe KXrY = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J) ∧ cE P2 K_X + cE P2 K_VY - cE P2 KXVY = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
 intro J KV Pc K_U KYr2 KUYr P2 KV' KYr3 KVYr Pe K_Xr KY5 KXrY K_X K_VY KXVY
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hPc : iP Pc := pPmf _ hJ
 have hP2 : iP P2 := pPmf _ hJ
 have hPe : iP Pe := pPmf _ hJ
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 refine ⟨?_, ?_, ?_, ?_⟩
 · -- E2:
   let Q2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.2.1))) J
   have hKU : iK K_U := ⟨fun _ _ => hpU.1 _ _, fun _ => hpU.2 _⟩
   have hKYr2 : iK KYr2 := cK_K (pPmf _ hJ) yr0
   have hKUYr : iK KUYr := cK_K (pPmf _ hJ) (u0, yr0)
   have h1 : cE Pc K_U + cE Pc KYr2 - cE Pc KUYr = cmi Q2 := by
     refine cE_ac hPc hKU hKYr2 hKUYr Q2 ?_ ?_ ?_ ?_
     · dsimp only [Q2]; rw [pc]; ext ⟨⟨q0, w', xr'⟩, u'⟩
       have hP : Pc (q0, w', xr') = pQ q0 * pW q0 w' * pXr (w', q0) xr' := by
         unfold Pc push J thm7Joint; simp_rw [spt]
         rw [sum_eq_single q0]
         · rw [sum_eq_single w']
           · have h2 : ∀ u'' : U, ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if (q0, w', xr'') = (q0, w', xr') then pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u'', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' := by
               intro u'' x''; rw [sum_eq_single xr']
               · simp_rw [ite_true, ← ms, hpV.2, mul_one]
                 have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
                 simp_rw [← ms]; rw [hW1, mul_one]
               · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
               · exact nu
             simp_rw [h2]
             calc ∑ u'' : U, ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pXr (w', q0) xr') * ∑ u'' : U, pU (w', q0) u'' * ∑ x'' : X, pX (u'', q0) x'' := by simp_rw [ms]; refine sc fun _ _ => sc fun _ _ => by ring
               _ = pQ q0 * pW q0 w' * pXr (w', q0) xr' := by simp_rw [hpX.2, mul_one, hpU.2, mul_one]
           · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
           · exact nu
         · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
         · exact nu
       dsimp [K_U]; rw [hP]; unfold push J thm7Joint; dsimp only [Function.comp_def]; simp_rw [spt]
       rw [sum_eq_single q0]
       · rw [sum_eq_single w']
         · rw [sum_eq_single u']
           · have h2 : ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if ((q0, w', xr''), u') = ((q0, w', xr'), u') then pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' := by
               intro x''; rw [sum_eq_single xr']
               · simp_rw [ite_true, ← ms, hpV.2, mul_one]
                 have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
                 simp_rw [← ms]; rw [hW1, mul_one]
               · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
               · exact nu
             simp_rw [h2]
             calc pQ q0 * pW q0 w' * pXr (w', q0) xr' * pU (w', q0) u' = (pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr') * ∑ x'' : X, pX (u', q0) x'' := by rw [hpX.2, mul_one]; ring
               _ = ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' := by rw [ms]; refine sc fun _ _ => by ring
           · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
           · exact nu
         · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
         · exact nu
       · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
       · exact nu
     · dsimp only [Q2]; rw [pc]; ext ⟨s, yr'⟩
       have hp : Pc s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
       change Pc s * KYr2 s yr' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp only [Q2]; rw [pc]; ext ⟨s, uyr⟩
       have hp : Pc s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
       change Pc s * KUYr s uyr = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp [Q2, Pc]; rw [pc]; rfl
   rw [h1]
   let eC : (Q × Wa × Xr) ≃ (Wa × Xr × Q) :=
     ⟨fun s => (s.2.1, s.2.2, s.1), fun s => (s.2.2, s.1, s.2.1), fun _ => rfl, fun _ => rfl⟩
   have heq : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) J =
       push (fun t : U × Yr × (Q × Wa × Xr) => (eR U t.1, eR Yr t.2.1, eC t.2.2)) Q2 := by
     dsimp [Q2, eC]; rw [pc]; rfl
   rw [heq, cmi_equiv]
 · -- E3:
   let Q3 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.1, t.2.2.1, t.2.2.2.2.1))) J
   have hKV' : iK KV' := ⟨fun _ _ => hKV.1 _ _, fun _ => hKV.2 _⟩
   have hKYr3 : iK KYr3 := cK_K (pPmf _ hJ) yr0
   have hKVYr : iK KVYr := cK_K (pPmf _ hJ) (v0, yr0)
   have h1 : cE P2 KV' + cE P2 KYr3 - cE P2 KVYr = cmi Q3 := by
     refine cE_ac hP2 hKV' hKYr3 hKVYr Q3 ?_ ?_ ?_ ?_
     · dsimp only [Q3]; rw [pc]; ext ⟨⟨q0, u', xr'⟩, v'⟩
       have hp : P2 (q0, u', xr') = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) (u', xr', q0) := by
         rw [pc]; unfold P2 push; refine sc fun t _ => ?_
         dsimp only [Function.comp_def]
         by_cases h : (t.1, t.2.2.1, t.2.2.2.2.1) = (q0, u', xr')
         · have h' : (t.2.2.1, t.2.2.2.2.1, t.1) = (u', xr', q0) := by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.2.2, h.1⟩
           rw [if_pos h, if_pos h']
         · have h' : (t.2.2.1, t.2.2.2.2.1, t.1) ≠ (u', xr', q0) := fun h2 => h (by simp only [Prod.mk.injEq] at h2 ⊢; exact ⟨h2.2.2, h2.1, h2.2.1⟩)
           rw [if_neg h, if_neg h']
       change P2 (q0, u', xr') * KV (u', xr', q0) v' = _
       rw [hp, mcK (pPmf _ hJ)]
       unfold push; refine sc fun t _ => ?_
       dsimp only [Function.comp_def]
       by_cases h : ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2) = ((u', xr', q0), v')
       · have h' : ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.2) = ((q0, u', xr'), v') := by
           simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1.2.2, h.1.1, h.1.2.1⟩, h.2⟩
         rw [if_pos h, if_pos h']
       · have h' : ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.2) ≠ ((q0, u', xr'), v') := fun h2 => h (by
           simp only [Prod.mk.injEq] at h2 ⊢; exact ⟨⟨h2.1.2.1, h2.1.2.2, h2.1.1⟩, h2.2⟩)
         rw [if_neg h, if_neg h']
     · dsimp only [Q3]; rw [pc]; ext ⟨s, yr'⟩
       have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
       change P2 s * KYr3 s yr' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp only [Q3]; rw [pc]; ext ⟨s, vyr⟩
       have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
       change P2 s * KVYr s vyr = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp [Q3, P2]; rw [pc]; rfl
   rw [h1]
   let eC : (Q × U × Xr) ≃ (U × Xr × Q) :=
     ⟨fun s => (s.2.1, s.2.2, s.1), fun s => (s.2.2, s.1, s.2.1), fun _ => rfl, fun _ => rfl⟩
   have heq : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J =
       push (fun t : V × Yr × (Q × U × Xr) => (eR V t.1, eR Yr t.2.1, eC t.2.2)) Q3 := by
     dsimp [Q3, eC]; rw [pc]; rfl
   rw [heq, cmi_equiv]
 · -- E5:
   let Q5 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.1, t.2.1))) J
   have hKXr : iK K_Xr := ⟨fun _ _ => hpXr.1 _ _, fun _ => hpXr.2 _⟩
   have hKY5 : iK KY5 := cK_K (pPmf _ hJ) y0
   have hKXrY : iK KXrY := cK_K (pPmf _ hJ) (xr0, y0)
   have h1 : cE Pe K_Xr + cE Pe KY5 - cE Pe KXrY = cmi Q5 := by
     refine cE_ac hPe hKXr hKY5 hKXrY Q5 ?_ ?_ ?_ ?_
     · dsimp only [Q5]; rw [pc]; ext ⟨⟨q0, w'⟩, xr'⟩
       have hP : Pe (q0, w') = pQ q0 * pW q0 w' := by
         unfold Pe push J thm7Joint; simp_rw [spt]
         rw [sum_eq_single q0]
         · rw [sum_eq_single w']
           · simp_rw [ite_true, ← ms, hpV.2, mul_one]
             have hW1 : ∀ x'' xr'', ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr'') (y'', yr'') = 1 := fun x'' xr'' => by simpa [spt] using hW.2 (x'', xr'')
             simp_rw [← ms]; simp_rw [hW1, mul_one]
             simp_rw [← ms, hpXr.2, mul_one]
             simp_rw [← ms, hpX.2, mul_one]
             simp_rw [← ms, hpU.2, mul_one]
           · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
           · exact nu
         · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
         · exact nu
       dsimp [K_Xr]; rw [hP]; unfold push J thm7Joint; dsimp only [Function.comp_def]; simp_rw [spt]
       rw [sum_eq_single q0]
       · rw [sum_eq_single w']
         · have h2 : ∀ u'' : U, ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if ((q0, w'), xr'') = ((q0, w'), xr') then pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u'', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' := by
             intro u'' x''; rw [sum_eq_single xr']
             · simp_rw [ite_true, ← ms, hpV.2, mul_one]
               have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
               simp_rw [← ms]; rw [hW1, mul_one]
             · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
             · exact nu
           simp_rw [h2]
           calc pQ q0 * pW q0 w' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pXr (w', q0) xr') * ∑ u'' : U, pU (w', q0) u'' * ∑ x'' : X, pX (u'', q0) x'' := by simp_rw [hpX.2, mul_one, hpU.2, mul_one]
             _ = ∑ u'' : U, ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u'' * pX (u'', q0) x'' * pXr (w', q0) xr' := by simp_rw [ms]; refine sc fun _ _ => sc fun _ _ => by ring
         · intro w'' _ hw''; exact sz6 fun _ _ _ _ _ _ =>by simp [hw'']
         · exact nu
       · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
       · exact nu
     · dsimp only [Q5]; rw [pc]; ext ⟨s, y'⟩
       have hp : Pe s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J) s := by rw [pc]; rfl
       change Pe s * KY5 s y' = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp only [Q5]; rw [pc]; ext ⟨s, xry⟩
       have hp : Pe s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
       change Pe s * KXrY s xry = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp [Q5, Pe]; rw [pc]; rfl
   rw [h1]
   have heq : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J =
       push (fun t : Xr × Y × (Q × Wa) => (eR Xr t.1, eR Y t.2.1, eP Q Wa t.2.2)) Q5 := by
     dsimp [Q5]; rw [pc]; rfl
   rw [heq, cmi_equiv]
 · -- E7a-same:
   let Q7 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.1, t.2.2.1, t.2.2.2.2.1))) J
   have hKX : iK K_X := ⟨fun _ _ => hpX.1 _ _, fun _ => hpX.2 _⟩
   have hKVY : iK K_VY := cK_K (pPmf _ hJ) (v0, y0)
   have hKXVY : iK KXVY := cK_K (pPmf _ hJ) (x0, (v0, y0))
   have h1 : cE P2 K_X + cE P2 K_VY - cE P2 KXVY = cmi Q7 := by
     refine cE_ac hP2 hKX hKVY hKXVY Q7 ?_ ?_ ?_ ?_
     · dsimp only [Q7]; rw [pc]; ext ⟨⟨q0, u', xr'⟩, x'⟩
       have hL : push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.1)) J ((q0, u', xr'), x') = (∑ w' : Wa, pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr') * pX (u', q0) x' := by
         unfold push J thm7Joint; simp_rw [spt]
         rw [sum_eq_single q0]
         · rw [sm]; refine sc fun w' _ => ?_
           rw [sum_eq_single u']
           · rw [sum_eq_single x']
             · rw [sum_eq_single xr']
               · simp_rw [ite_true, ← ms, hpV.2, mul_one]
                 have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x', xr')
                 simp_rw [← ms]; rw [hW1, mul_one]; ring
               · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
               · exact nu
             · intro x'' _ hx''; exact sz4 fun _ _ _ _ =>by simp [hx'']
             · exact nu
           · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
           · exact nu
         · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
         · exact nu
       have hR : P2 (q0, u', xr') = ∑ w' : Wa, pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr' := by
         unfold P2 push J thm7Joint; simp_rw [spt]
         rw [sum_eq_single q0]
         · refine sc fun w' _ => ?_
           rw [sum_eq_single u']
           · have h2 : ∀ x'' : X, ∑ xr'' : Xr, ∑ y'' : Y, ∑ yr'' : Yr, ∑ v'' : V, (if (q0, u', xr'') = (q0, u', xr') then pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr'' * W (x'', xr'') (y'', yr'') * pV (u', xr'', yr'', q0) v'' else 0) = pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' := by
               intro x''; rw [sum_eq_single xr']
               · simp_rw [ite_true, ← ms, hpV.2, mul_one]
                 have hW1 : ∑ y'' : Y, ∑ yr'' : Yr, W (x'', xr') (y'', yr'') = 1 := by simpa [spt] using hW.2 (x'', xr')
                 simp_rw [← ms]; rw [hW1, mul_one]
               · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
               · exact nu
             simp_rw [h2]
             calc ∑ x'' : X, pQ q0 * pW q0 w' * pU (w', q0) u' * pX (u', q0) x'' * pXr (w', q0) xr' = (pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr') * ∑ x'' : X, pX (u', q0) x'' := by rw [ms]; refine sc fun _ _ => by ring
               _ = pQ q0 * pW q0 w' * pU (w', q0) u' * pXr (w', q0) xr' := by rw [hpX.2, mul_one]
           · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
           · exact nu
         · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
         · exact nu
       dsimp only [K_X, Function.comp_def]; rw [hL, hR]
     · dsimp only [Q7]; rw [pc]; ext ⟨s, vy⟩
       have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J) s := by rw [pc]; rfl
       change P2 s * K_VY s vy = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp only [Q7]; rw [pc]; ext ⟨s, xvy⟩
       have hp : P2 s = push Prod.fst (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J) s := by rw [pc]; rfl
       change P2 s * KXVY s xvy = _; rw [hp]; exact mcK (pPmf _ hJ) _ _ _
     · dsimp [Q7, P2]; rw [pc]; rfl
   rw [h1]
   let eC : (Q × U × Xr) ≃ (U × Xr × Q) :=
     ⟨fun s => (s.2.1, s.2.2, s.1), fun s => (s.2.2, s.1, s.2.1), fun _ => rfl, fun _ => rfl⟩
   have heq : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J =
       push (fun t : X × (V × Y) × (Q × U × Xr) => (eR X t.1, eR (V × Y) t.2.1, eC t.2.2)) Q7 := by
     dsimp [Q7, eC]; rw [pc]; rfl
   rw [heq, cmi_equiv]
lemma t7_ige {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) ≤
   cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J) := by
 intro J
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 let p1 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.2.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J
 let p2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, (t.2.2.2.2.2.1, t.2.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J
 have hsw : cmi p1 = cmi p2 := by
   have h : p1 = push (fun t : V × (Y × Yr) × (U × Xr × Q) => (eR V t.1, eP Y Yr t.2.1, eR _ t.2.2)) p2 := by dsimp [p1, p2]; rw [pc]; rfl
   rw [h, cmi_equiv]
 have hcr1 := cmi_cr p1
 have hcr2 := cmi_cr p2
 have hnn : 0 ≤ cmi (push (fun t : V × (Y × Yr) × (U × Xr × Q) => (t.1, t.2.1.1, t.2.2)) p2) := cmi_nn (pPmf _ (pPmf _ hJ))
 have h0 : cmi (push (fun t : V × (Yr × Y) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p1) = 0 := by
   let p_target := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) J
   have hci : cmi p_target = 0 := by
     refine cmi0_ci (pPmf _ hJ) (p1 := fun (p : Y × (U × Xr × Yr × Q)) => ∑ w : Wa, ∑ x : X, pQ p.2.2.2.2 * pW p.2.2.2.2 w * pU (w, p.2.2.2.2) p.2.1 * pX (p.2.1, p.2.2.2.2) x * pXr (w, p.2.2.2.2) p.2.2.1 * W (x, p.2.2.1) (p.1, p.2.2.2.1)) (K := fun (c : U × Xr × Yr × Q) (v : V) => pV (c.1, c.2.1, c.2.2.1, c.2.2.2) v) ⟨fun _ _ => hpV.1 _ _, fun _ => hpV.2 _⟩ ?_
     intro y v ⟨u', xr', yr', q0⟩
     unfold p_target push J thm7Joint; simp_rw [spt]
     rw [sum_eq_single q0]
     · rw [sm]; refine sc fun w' _ => ?_
       rw [sum_eq_single u']
       · rw [sm]; refine sc fun x' _ => ?_
         rw [sum_eq_single xr']
         · rw [sum_eq_single y]
           · rw [sum_eq_single yr']
             · rw [sum_eq_single v]
               · simp
               · intro v' _ hv'; simp [hv']
               · exact nu
             · intro yr'' _ hyr''; exact sz0 fun _ => by simp [hyr'']
             · exact nu
           · intro y'' _ hy''; exact sz2 fun _ _ =>by simp [hy'']
           · exact nu
         · intro xr'' _ hxr''; exact sz3 fun _ _ _ =>by simp [hxr'']
         · exact nu
       · intro u'' _ hu''; exact sz5 fun _ _ _ _ _ =>by simp [hu'']
       · exact nu
     · intro q' _ hq'; exact sz7 fun _ _ _ _ _ _ _ =>by simp [hq']
     · exact nu
   let eC : (Yr × (U × Xr × Q)) ≃ (U × Xr × Yr × Q) :=
     ⟨fun s => (s.2.1, s.2.2.1, s.1, s.2.2.2), fun s => (s.2.2.1, (s.1, s.2.1, s.2.2.2)), fun _ => rfl, fun _ => rfl⟩
   have h2 : cmi (push (fun t : V × (Yr × Y) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p1) = cmi (push (fun t : V × Y × (U × Xr × Yr × Q) => (t.2.1, t.1, t.2.2)) (push (fun t : V × Y × (Yr × (U × Xr × Q)) => (eR V t.1, eR Y t.2.1, eC t.2.2)) (push (fun t : V × (Yr × Y) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p1))) := by
     rw [cmi_symm, cmi_equiv]
   have h3 : push (fun t : V × Y × (U × Xr × Yr × Q) => (t.2.1, t.1, t.2.2)) (push (fun t : V × Y × (Yr × (U × Xr × Q)) => (eR V t.1, eR Y t.2.1, eC t.2.2)) (push (fun t : V × (Yr × Y) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p1)) = p_target := by
     dsimp [p1, p_target, eC]; rw [pc, pc, pc]; rfl
   rw [h2, h3, hci]
 have h1 : push (fun t : V × (Yr × Y) × (U × Xr × Q) => (t.1, t.2.1.1, t.2.2)) p1 =
     push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J := by
   dsimp [p1]; rw [pc]; rfl
 have h2 : cmi (push (fun t : V × (Y × Yr) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p2) = cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J) := by
   let eC : (Y × (U × Xr × Q)) ≃ (U × Xr × Y × Q) :=
     ⟨fun s => (s.2.1, s.2.2.1, s.1, s.2.2.2), fun s => (s.2.2.1, (s.1, s.2.1, s.2.2.2)), fun _ => rfl, fun _ => rfl⟩
   have h : push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J =
       push (fun t : V × Yr × (U × Xr × Y × Q) => (t.2.1, t.1, t.2.2)) (push (fun t : V × Yr × (Y × (U × Xr × Q)) => (eR V t.1, eR Yr t.2.1, eC t.2.2)) (push (fun t : V × (Y × Yr) × (U × Xr × Q) => (t.1, t.2.1.2, (t.2.1.1, t.2.2))) p2)) := by
     dsimp [p2, eC]; rw [pc, pc, pc]; rfl
   rw [h, cmi_symm, cmi_equiv]
 rw [h1, h0, add_zero] at hcr1
 rw [h2] at hcr2
 linarith
set_option maxHeartbeats 4000000 in
lemma sb_err {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (w0 : Wa) (u0 : U) (x0 : X) (xr0 : Xr) (y0 : Y) (yr0 : Yr) (v0 : V) :
   let J := thm7Joint W pQ pW pU pX pXr pV
   let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
   let Pc := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1)) J
   let K_U : (Q × Wa × Xr) → U → ℝ := fun s a => pU (s.2.1, s.1) a
   let KYr2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   let KUYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, yr0)
   let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
   let KV' : (Q × U × Xr) → V → ℝ := fun s v => KV (s.2.1, s.2.2, s.1) v
   let KYr3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
   let KVYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) (v0, yr0)
   let Pe := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1)) J
   let K_Xr : (Q × Wa) → Xr → ℝ := fun s a => pXr (s.2, s.1) a
   let KY5 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J) y0
   let KXrY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J) (xr0, y0)
   let Kc1 : Q → (Wa × U × X × Xr × V) → ℝ := fun q0 s => pW q0 s.1 * pU (s.1, q0) s.2.1 * pX (s.2.1, q0) s.2.2.1 * pXr (s.1, q0) s.2.2.2.1 * KV (s.2.1, s.2.2.2.1, q0) s.2.2.2.2
   let K_Y1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) y0
   let K_J1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((w0, u0, x0, xr0, v0), y0)
   let K_X : (Q × U × Xr) → X → ℝ := fun s a => pX (s.2.1, s.1) a
   let K_VY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J) (v0, y0)
   let KXVY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J) (x0, (v0, y0))
   let Kc2 : (Q × U × Xr) → (X × V) → ℝ := fun s xv => pX (s.2.1, s.1) xv.1 * KV (s.2.1, s.2.2, s.1) xv.2
   let KY2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) y0
   let KJ2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, v0), y0)
   let Pd := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J
   let Kc3 : (Q × Wa × U) → (X × Xr × V) → ℝ := fun s xxrv => pX (s.2.2, s.1) xxrv.1 * pXr (s.2.1, s.1) xxrv.2.1 * KV (s.2.2, xxrv.2.1, s.1) xxrv.2.2
   let K_Y3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) y0
   let K_J3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, xr0, v0), y0)
   ∃ C : ℝ, 0 ≤ C ∧ ∀ {n M1 M2 K S : ℕ} (hn : 0 < n) (hM1 : 0 < M1) (hM2 : 0 < M2) (hK : 0 < K) (hS : 0 < S) {δ₀ : ℝ} (hd0p : 0 < δ₀) (hd3l : let δ₁ := δ₀ + δ₀ + δ₀ * δ₀; let δ₂ := δ₁ + δ₁ + δ₁ * δ₁; δ₂ + δ₂ + δ₂ * δ₂ < 1 / 2) {q : Fn n Q} (hq : STyp pQ δ₀ q),
       let δ₁ := δ₀ + δ₀ + δ₀ * δ₀
       let δ₂ := δ₁ + δ₁ + δ₁ * δ₁
       let δ₃ := δ₂ + δ₂ + δ₂ * δ₂
       let CB := BCB Wa U X Xr V n M1 M2 K S
       let cP : CB → ℝ := bCBp pW pXr pU pX KV q
       ∃ (tx : CB → Fin M1 → Fin M1 → Fin M2 → Fn n X) (rtx : CB → Fin M1 → Fin K → Fn n Xr) (rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K) (dec1 : CB → Fin M1 → Fin K → (Fn n Y) → Fin M1 × Fin M2) (dec2 : CB → Fin M1 → (Fn n Y) → Fin K), ∀ (a0 : Fin M1) (k0 : Fin K) (a1 : Fin M1) (a2 : Fin M2), (∑ cb : CB, cP cb * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i))) ≤ C / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) + C / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + C / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) + (if Subsingleton V then 0 else Real.exp (-((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)))) + ((M1 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) + ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) + ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) * (K : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) + ((M2 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) + ((M2 - 1 : ℕ) : ℝ) * (if S = 1 then 0 else (S : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) + ((M2 - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := by
 intro J KV Pc K_U KYr2 KUYr P2 KV' KYr3 KVYr Pe K_Xr KY5 KXrY Kc1 K_Y1 K_J1 K_X K_VY KXVY Kc2 KY2 KJ2 Pd Kc3 K_Y3 K_J3
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 have hKAll : iK (t7KA W pW pXr pU pX) := t7KAllK hW hpW hpXr hpU hpX
 obtain ⟨C1, hC1_nn, hC1⟩ := st_ch hpQ hKAll
 obtain ⟨C3, hC3_nn, hE3⟩ := eE3 hW hpQ hpW hpU hpX hpXr hpV w0 x0 y0 u0 xr0 yr0 v0
 obtain ⟨C4, hC4_nn, hE4⟩ := eE4 hW hpQ hpW hpU hpX hpXr hpV w0 x0 y0 u0 xr0 yr0 v0
 refine ⟨C1 + C3 + C4, by positivity, ?_⟩
 intro n M1 M2 K S hn hM1 hM2 hK hS δ₀ hd0p hd3l q hq δ₁ δ₂ δ₃ CB cP
 have hd1p : 0 < δ₁ := by dsimp [δ₁]; positivity
 have hd2p : 0 < δ₂ := by dsimp [δ₂]; positivity
 have hd3p : 0 < δ₃ := by dsimp [δ₃]; positivity
 have hd01 : δ₀ ≤ δ₁ := by dsimp [δ₁]; nlinarith
 have hd12 : δ₁ ≤ δ₂ := by dsimp [δ₂]; nlinarith
 have hd23 : δ₂ ≤ δ₃ := by dsimp [δ₃]; nlinarith
 have hd3l1 : δ₃ < 1 := by linarith [hd3l]
 have hd2l : δ₂ < 1 := by linarith
 have hd1l : δ₁ < 1 := by linarith
 have hd0l : δ₀ < 1 := by linarith
 let Ph := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.2.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1))) J
 let P4 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1, t.2.2.1, t.2.2.2.2.2.2.1)) J
 let P5 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1)) J
 let P3 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
 let P6 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) J
 let Pf := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.2.1)) J
 let Pg := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J
 let Pa := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) J
 let P9 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)) J
 let P8 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
 let Pb := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1, t.2.2.2.2.2.1)) J
 let P7 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) J
 let dM1 : Fin M1 := ⟨0, hM1⟩
 let dM2 : Fin M2 := ⟨0, hM2⟩
 let dK : Fin K := ⟨0, hK⟩
 let dS : Fin S := ⟨0, hS⟩
 let dKS : Fin K × Fin S := (dK, dS)
 let tx : CB → Fin M1 → Fin M1 → Fin M2 → Fn n X := fun cb m1_p m1_c m2_c => (cb m1_p).2.2.2.1 m1_c m2_c
 let rtx : CB → Fin M1 → Fin K → Fn n Xr := fun cb m1_p k_p => (cb m1_p).2.1 k_p
 let rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K := fun cb m1_p k_p yr =>
   let row := cb m1_p
   let m1_hat : Fin M1 := if h : ∃! m1' : Fin M1, STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k_p i, row.2.2.1 m1' i, yr i)) then Classical.choose h else dM1
   let kh := pF (fun ks : Fin K × Fin S => STyp P3 δ₂ (fun i => (q i, row.2.2.1 m1_hat i, row.2.1 k_p i, yr i, row.2.2.2.2 k_p m1_hat ks i))) dKS
   (m1_hat, kh.1)
 let dec1 : CB → Fin M1 → Fin K → (Fn n Y) → Fin M1 × Fin M2 := fun cb m1_c k_hat y => if h : ∃! p : Fin M1 × Fin M2, ∃ (k' : Fin K) (s' : Fin S), STyp P7 δ₃ (fun i => (q i, (cb p.1).1 i, (cb p.1).2.2.1 m1_c i, (cb p.1).2.2.2.1 m1_c p.2 i, (cb p.1).2.1 k' i, y i, (cb p.1).2.2.2.2 k' m1_c (k_hat, s') i)) then Classical.choose h else (dM1, dM2)
 let dec2 : CB → Fin M1 → (Fn n Y) → Fin K := fun cb m1_p y =>
   let row := cb m1_p
   if h : ∃! k' : Fin K, STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k' i, y i))
   then Classical.choose h else dK
 refine ⟨tx, rtx, rE, dec1, dec2, ?_⟩
 intro a0 k0 a1 a2
 have hrP := rCBp_P hpW hpXr hpU hpX hKV (n := n) (M1 := M1) (M2 := M2) (K := K) (S := S) q
 have hcP := bCBp_P hpW hpXr hpU hpX hKV (n := n) (M1 := M1) (M2 := M2) (K := K) (S := S) q
 let ksH (row : RCB Wa U X Xr V n M1 M2 K S) (yr : Fn n Yr) : Fin K × Fin S := pF (fun ks : Fin K × Fin S => STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks i))) dKS
 let E1 (cb : CB) (yr : Fn n Yr) (y : Fn n Y) : Prop :=
   let r := cb a0
   ¬ STyp Ph δ₁ (fun i => (q i, (r.1 i, r.2.1 k0 i, r.2.2.1 a1 i, r.2.2.2.1 a1 a2 i, y i, yr i)))
 let E2 (cb : CB) (yr : Fn n Yr) : Prop :=
   let r := cb a0
   STyp P5 δ₁ (fun i => (q i, r.1 i, r.2.1 k0 i, yr i)) ∧ ∃ m1' : Fin M1, m1' ≠ a1 ∧ STyp P4 δ₁ (fun i => (q i, r.1 i, r.2.1 k0 i, r.2.2.1 m1' i, yr i))
 let E3 (cb : CB) (yr : Fn n Yr) : Prop :=
   let r := cb a0
   (¬ Subsingleton V) ∧ ∀ ks : Fin K × Fin S, ¬ STyp P3 δ₂ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, yr i, r.2.2.2.2 k0 a1 ks i))
 let E4 (cb : CB) (yr : Fn n Yr) (y : Fn n Y) : Prop :=
   let r := cb a0
   let vh := r.2.2.2.2 k0 a1 (ksH r yr)
   STyp P3 δ₂ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, yr i, vh i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, r.1 i, r.2.2.1 a1 i, r.2.2.2.1 a1 a2 i, r.2.1 k0 i, y i, vh i))
 let E5 (cb : CB) (y : Fn n Y) : Prop :=
   let r := cb a0
   STyp Pf δ₃ (fun i => (q i, r.1 i, y i)) ∧ ∃ k' : Fin K, k' ≠ k0 ∧ STyp P6 δ₃ (fun i => (q i, r.1 i, r.2.1 k' i, y i))
 let E6 (cb : CB) (yr : Fn n Yr) (y : Fn n Y) : Prop :=
   let k_h := (ksH (cb a0) yr).1
   STyp Pg δ₃ (fun i => (q i, y i)) ∧ ∃ (m1' : Fin M1), m1' ≠ a0 ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), STyp P7 δ₃ (fun i => (q i, (cb m1').1 i, (cb m1').2.2.1 a1 i, (cb m1').2.2.2.1 a1 m2' i, (cb m1').2.1 k' i, y i, (cb m1').2.2.2.2 k' a1 (k_h, s') i))
 let E7s (cb : CB) (yr : Fn n Yr) (y : Fn n Y) : Prop :=
   let r := cb a0
   let vh := r.2.2.2.2 k0 a1 (ksH r yr)
   STyp P9 δ₃ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, vh i, y i)) ∧ ∃ m2' : Fin M2, m2' ≠ a2 ∧ STyp P8 δ₃ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, r.2.2.2.1 a1 m2' i, y i, vh i))
 let E7d (cb : CB) (yr : Fn n Yr) (y : Fn n Y) : Prop :=
   let r := cb a0
   let ks_h := ksH r yr
   STyp Pa δ₃ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, y i)) ∧ (∃ ks : Fin K × Fin S, STyp P3 δ₂ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, yr i, r.2.2.2.2 k0 a1 ks i))) ∧ ∃ (m2' : Fin M2) (s' : Fin S), m2' ≠ a2 ∧ s' ≠ ks_h.2 ∧ STyp P8 δ₃ (fun i => (q i, r.2.2.1 a1 i, r.2.1 k0 i, r.2.2.2.1 a1 m2' i, y i, r.2.2.2.2 k0 a1 (ks_h.1, s') i))
 let E7b (cb : CB) (yr : Fn n Yr) (y : Fn n Y) : Prop :=
   let r := cb a0
   let k_h := (ksH r yr).1
   STyp Pb δ₃ (fun i => (q i, r.1 i, r.2.2.1 a1 i, y i)) ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), m2' ≠ a2 ∧ k' ≠ k0 ∧ STyp P7 δ₃ (fun i => (q i, r.1 i, r.2.2.1 a1 i, r.2.2.2.1 a1 m2' i, r.2.1 k' i, y i, r.2.2.2.2 k' a1 (k_h, s') i))
 have hpt : ∀ (cb : CB) (yr : Fn n Yr) (y : Fn n Y), (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else 1) ≤ (if E1 cb yr y then 1 else 0) + (if E2 cb yr then 1 else 0) + (if E3 cb yr then 1 else 0) + (if E4 cb yr y then 1 else 0) + (if E5 cb y then 1 else 0) + (if E6 cb yr y then 1 else 0) + (if E7s cb yr y then 1 else 0) + (if E7d cb yr y then 1 else 0) + (if E7b cb yr y then 1 else 0) := by
   intro cb yr y
   by_cases hbad : E1 cb yr y ∨ E2 cb yr ∨ E3 cb yr ∨ E4 cb yr y ∨ E5 cb y ∨ E6 cb yr y ∨ E7s cb yr y ∨ E7d cb yr y ∨ E7b cb yr y
   · have hle1 : (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
     have hge1 : (1 : ℝ) ≤ (if E1 cb yr y then 1 else 0) + (if E2 cb yr then 1 else 0) + (if E3 cb yr then 1 else 0) + (if E4 cb yr y then 1 else 0) + (if E5 cb y then 1 else 0) + (if E6 cb yr y then 1 else 0) + (if E7s cb yr y then 1 else 0) + (if E7d cb yr y then 1 else 0) + (if E7b cb yr y then 1 else 0) := by
       have h10 : (0 : ℝ) ≤ if E1 cb yr y then 1 else 0 := by split_ifs <;> norm_num
       have h20 : (0 : ℝ) ≤ if E2 cb yr then 1 else 0 := by split_ifs <;> norm_num
       have h30 : (0 : ℝ) ≤ if E3 cb yr then 1 else 0 := by split_ifs <;> norm_num
       have h40 : (0 : ℝ) ≤ if E4 cb yr y then 1 else 0 := by split_ifs <;> norm_num
       have h50 : (0 : ℝ) ≤ if E5 cb y then 1 else 0 := by split_ifs <;> norm_num
       have h60 : (0 : ℝ) ≤ if E6 cb yr y then 1 else 0 := by split_ifs <;> norm_num
       have h70 : (0 : ℝ) ≤ if E7s cb yr y then 1 else 0 := by split_ifs <;> norm_num
       have h80 : (0 : ℝ) ≤ if E7d cb yr y then 1 else 0 := by split_ifs <;> norm_num
       have h90 : (0 : ℝ) ≤ if E7b cb yr y then 1 else 0 := by split_ifs <;> norm_num
       rcases hbad with h | h | h | h | h | h | h | h | h <;> rw [if_pos h] <;> linarith
     exact hle1.trans hge1
   · push Not at hbad
     rcases hbad with ⟨h1, h2, h3, h4, h5, h6, h7as, h7ad, h7b⟩
     have hall : STyp Ph δ₁ (fun i => (q i, ((cb a0).1 i, (cb a0).2.1 k0 i, (cb a0).2.2.1 a1 i, (cb a0).2.2.2.1 a1 a2 i, y i, yr i))) := by dsimp [E1] at h1; exact of_not_not h1
     have hQWXrUYr : STyp P4 δ₁ (fun i => (q i, (cb a0).1 i, (cb a0).2.1 k0 i, (cb a0).2.2.1 a1 i, yr i)) := by
       have hp := styp_push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2)) hall
       have heq : push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2)) Ph = P4 := by dsimp [Ph, P4]; rw [pc]; rfl
       rw [heq] at hp; exact hp
     have hQWXrYr : STyp P5 δ₁ (fun i => (q i, (cb a0).1 i, (cb a0).2.1 k0 i, yr i)) := by
       have hp := styp_push (fun p : Q × Wa × Xr × U × Yr => (p.1, p.2.1, p.2.2.1, p.2.2.2.2)) hQWXrUYr
       have heq : push (fun p : Q × Wa × Xr × U × Yr => (p.1, p.2.1, p.2.2.1, p.2.2.2.2)) P4 = P5 := by dsimp [P4, P5]; rw [pc]; rfl
       rw [heq] at hp; exact hp
     have hQY5 : STyp P6 δ₃ (fun i => (q i, (cb a0).1 i, (cb a0).2.1 k0 i, y i)) := by
       have hp := styp_push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.2.1)) hall
       have heq : push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.2.1)) Ph = P6 := by dsimp [Ph, P6]; rw [pc]; rfl
       rw [heq] at hp; exact styp_mono (pPmf _ hJ).1 (hd12.trans hd23) hp
     have hQY6 : STyp Pf δ₃ (fun i => (q i, (cb a0).1 i, y i)) := by
       have hp := styp_push (fun p : Q × Wa × Xr × Y => (p.1, p.2.1, p.2.2.2)) hQY5
       have heq : push (fun p : Q × Wa × Xr × Y => (p.1, p.2.1, p.2.2.2)) P6 = Pf := by dsimp [P6, Pf]; rw [pc]; rfl
       rw [heq] at hp; exact hp
     have hQY : STyp Pg δ₃ (fun i => (q i, y i)) := by
       have hp := styp_push (fun p : Q × Wa × Y => (p.1, p.2.2)) hQY6
       have heq : push (fun p : Q × Wa × Y => (p.1, p.2.2)) Pf = Pg := by dsimp [Pf, Pg]; rw [pc]; rfl
       rw [heq] at hp; exact hp
     have hQYr : STyp Pa δ₃ (fun i => (q i, (cb a0).2.2.1 a1 i, (cb a0).2.1 k0 i, y i)) := by
       have hp := styp_push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.2.1)) hall
       have heq : push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.2.1)) Ph = Pa := by dsimp [Ph, Pa]; rw [pc]; rfl
       rw [heq] at hp; exact styp_mono (pPmf _ hJ).1 (hd12.trans hd23) hp
     have hQWU : STyp Pb δ₃ (fun i => (q i, (cb a0).1 i, (cb a0).2.2.1 a1 i, y i)) := by
       have hp := styp_push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.2.1)) hall
       have heq : push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.2.1)) Ph = Pb := by dsimp [Ph, Pb]; rw [pc]; rfl
       rw [heq] at hp; exact styp_mono (pPmf _ hJ).1 (hd12.trans hd23) hp
     have hm1_eq : (rE cb a0 k0 yr).1 = a1 := by
       dsimp only [rE]
       exact cu_eq _ a1 dM1 hQWXrUYr fun m1' hne hst => h2 ⟨hQWXrYr, m1', hne, hst⟩
     have hxk : ∃ ks : Fin K × Fin S, STyp P3 δ₂ (fun i => (q i, (cb a0).2.2.1 a1 i, (cb a0).2.1 k0 i, yr i, (cb a0).2.2.2.2 k0 a1 ks i)) := by
       by_cases hsub : Subsingleton V
       · refine ⟨dKS, ?_⟩
         have hp := styp_push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2, v0)) hall
         have heq : push (fun p : Q × Wa × Xr × U × X × Y × Yr => (p.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2, v0)) Ph = P3 := by
           dsimp [Ph, P3]; rw [pc]; ext ⟨q1, u1, xr1, yr1, v1⟩
           have hv1 : v1 = v0 := Subsingleton.elim v1 v0
           rw [hv1]; unfold push; refine sc fun t _ => ?_
           dsimp only [Function.comp_def]
           have hvt : t.2.2.2.2.2.2.2 = v0 := Subsingleton.elim _ v0
           by_cases h : (t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, v0) = (q1, u1, xr1, yr1, v0)
           · rw [if_pos h, if_pos (by rwa [hvt])]
           · rw [if_neg h, if_neg (by rwa [hvt])]
         rw [heq] at hp
         have hseq : (fun i => (q i, (cb a0).2.2.1 a1 i, (cb a0).2.1 k0 i, yr i, (cb a0).2.2.2.2 k0 a1 dKS i)) = (fun i => (q i, (cb a0).2.2.1 a1 i, (cb a0).2.1 k0 i, yr i, v0)) := by
           funext i; congr 1; congr 1; congr 1; congr 1; exact Subsingleton.elim _ v0
         rw [hseq]; exact styp_mono (pPmf _ hJ).1 hd12 hp
       · by_contra hall'; exact h3 ⟨hsub, fun ks hst => hall' ⟨ks, hst⟩⟩
     have hkt : STyp P3 δ₂ (fun i => (q i, (cb a0).2.2.1 a1 i, (cb a0).2.1 k0 i, yr i, (cb a0).2.2.2.2 k0 a1 (ksH (cb a0) yr) i)) := (pF_s _ dKS hxk).1
     have htd1 : STyp P7 δ₃ (fun i => (q i, (cb a0).1 i, (cb a0).2.2.1 a1 i, (cb a0).2.2.2.1 a1 a2 i, (cb a0).2.1 k0 i, y i, (cb a0).2.2.2.2 k0 a1 (ksH (cb a0) yr) i)) := by dsimp [E4] at h4; by_contra hno; exact h4 ⟨hkt, hno⟩
     have hQVY : STyp P9 δ₃ (fun i => (q i, (cb a0).2.2.1 a1 i, (cb a0).2.1 k0 i, (cb a0).2.2.2.2 k0 a1 (ksH (cb a0) yr) i, y i)) := by
       have hp := styp_push (fun p : Q × Wa × U × X × Xr × Y × V => (p.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2, p.2.2.2.2.2.1)) htd1
       have heq : push (fun p : Q × Wa × U × X × Xr × Y × V => (p.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2, p.2.2.2.2.2.1)) P7 = P9 := by dsimp [P7, P9]; rw [pc]; rfl
       rw [heq] at hp; exact hp
     have hd2e : dec2 cb a0 y = k0 := by
       dsimp only [dec2]
       exact cu_eq _ k0 dK hQY5 fun k' hne hst => h5 ⟨hQY6, k', hne, hst⟩
     have hkhe : (rE cb a0 k0 yr).2 = (ksH (cb a0) yr).1 := by
       dsimp only [rE]; rw [show (if h : ∃! m1' : Fin M1, STyp P4 δ₁ (fun i => (q i, (cb a0).1 i, (cb a0).2.1 k0 i, (cb a0).2.2.1 m1' i, yr i)) then Classical.choose h else dM1) = a1 from hm1_eq]
     have hd1e : dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) := by
       rw [hkhe]; dsimp only [dec1]
       refine cu_eq _ (a0, a2) (dM1, dM2) ⟨k0, (ksH (cb a0) yr).2, htd1⟩ ?_
       rintro ⟨m1', m2'⟩ hne ⟨k', s', hst⟩
       by_cases hm1 : m1' = a0
       · subst m1'
         have hm2 : m2' ≠ a2 := fun h => hne (by subst h; rfl)
         by_cases hk : k' = k0
         · subst k'
           have hp := styp_push (fun p : Q × Wa × U × X × Xr × Y × V => (p.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2)) hst
           have heq : push (fun p : Q × Wa × U × X × Xr × Y × V => (p.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2)) P7 = P8 := by dsimp [P7, P8]; rw [pc]; rfl
           rw [heq] at hp
           by_cases hs : s' = (ksH (cb a0) yr).2
           · subst hs; exact h7as ⟨hQVY, m2', hm2, hp⟩
           · exact h7ad ⟨hQYr, hxk, m2', s', hm2, hs, hp⟩
         · exact h7b ⟨hQWU, m2', k', s', hm2, hk, hst⟩
       · exact h6 ⟨hQY, m1', hm1, m2', k', s', hst⟩
     rw [if_pos ⟨hm1_eq, hd1e, hd2e⟩]
     have h10 : (0 : ℝ) ≤ if E1 cb yr y then 1 else 0 := by split_ifs <;> norm_num
     have h20 : (0 : ℝ) ≤ if E2 cb yr then 1 else 0 := by split_ifs <;> norm_num
     have h30 : (0 : ℝ) ≤ if E3 cb yr then 1 else 0 := by split_ifs <;> norm_num
     have h40 : (0 : ℝ) ≤ if E4 cb yr y then 1 else 0 := by split_ifs <;> norm_num
     have h50 : (0 : ℝ) ≤ if E5 cb y then 1 else 0 := by split_ifs <;> norm_num
     have h60 : (0 : ℝ) ≤ if E6 cb yr y then 1 else 0 := by split_ifs <;> norm_num
     have h70 : (0 : ℝ) ≤ if E7s cb yr y then 1 else 0 := by split_ifs <;> norm_num
     have h80 : (0 : ℝ) ≤ if E7d cb yr y then 1 else 0 := by split_ifs <;> norm_num
     have h90 : (0 : ℝ) ≤ if E7b cb yr y then 1 else 0 := by split_ifs <;> norm_num
     linarith
 let eO (I : CB → (Fn n Yr) → (Fn n Y) → ℝ) : ℝ := ∑ cb : CB, cP cb * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i)) * I cb yr y
 have hss : (∑ cb : CB, cP cb * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i))) ≤ eO (fun cb yr y => if E1 cb yr y then 1 else 0) + eO (fun cb yr _ => if E2 cb yr then 1 else 0) + eO (fun cb yr _ => if E3 cb yr then 1 else 0) + eO (fun cb yr y => if E4 cb yr y then 1 else 0) + eO (fun cb _ y => if E5 cb y then 1 else 0) + eO (fun cb yr y => if E6 cb yr y then 1 else 0) + eO (fun cb yr y => if E7s cb yr y then 1 else 0) + eO (fun cb yr y => if E7d cb yr y then 1 else 0) + eO (fun cb yr y => if E7b cb yr y then 1 else 0) := by
   dsimp only [eO]
   simp_rw [← sum_add_distrib, ← mul_add, ← sum_add_distrib, ← mul_add]
   refine sl fun cb _ => ml (sl fun yr _ => sl fun y _ => ?_) (hcP.1 cb)
   have hWnn : 0 ≤ ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i) := pn fun _ => hW.1 _ _
   have hmul := ml (hpt cb yr y) hWnn
   have hL : (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i)) = (∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i)) * (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else 1) := by split_ifs <;> ring
   rw [hL]; exact hmul.trans_eq (by ring)
 have hbE1 : eO (fun cb yr y => if E1 cb yr y then 1 else 0) ≤ C1 / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E1]
   rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if ¬ STyp Ph δ₁ (fun i => (q i, (row.1 i, row.2.1 k0 i, row.2.2.1 a1 i, row.2.2.2.1 a1 a2 i, y i, yr i))) then (1 : ℝ) else 0))]
   rw [srA hpW hpXr hpU hpX hKV q k0 a1 a2 (fun w xr u x _ => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if ¬ STyp Ph δ₁ (fun i => (q i, (w i, xr i, u i, x i, y i, yr i))) then (1 : ℝ) else 0))]
   have hv1 : ∀ (u : Fn n U) (xr : Fn n Xr), ∑ vt : VT K S n V, ∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks) = 1 := fun u xr => by
     rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (u i, xr i, q i)) v)]
     exact p1 fun ks _ => pP_s1 hKV _
   simp_rw [← sm]; simp_rw [hv1, one_mul]
   rw [sa_t7]
   have hch := hC1 hn hd0p.le hd0l hd0p hq
   have hlaw := pQ_t7 (W := W) (pQ := pQ) (pW := pW) (pU := pU) (pX := pX) (pXr := pXr) hpV
   rw [hlaw] at hch
   refine le_trans (le_of_eq (sc fun s _ => ?_)) hch
   have hsi : (fun i => (q i, ((s i).1, (s i).2.1, (s i).2.2.1, (s i).2.2.2.1, (s i).2.2.2.2.1, (s i).2.2.2.2.2))) = (fun i => (q i, s i)) := rfl
   rw [hsi]; dsimp only [Ph, δ₁, J]
   by_cases hst : STyp (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, (t.2.1, t.2.2.2.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1))) (thm7Joint W pQ pW pU pX pXr pV)) (δ₀ + δ₀ + δ₀ * δ₀) (fun i => (q i, s i)) <;> simp [hst]
 have hbE2 : eO (fun cb yr _ => if E2 cb yr then 1 else 0) ≤ ((M1 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E2]
   rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp P5 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, yr i)) ∧ ∃ m1' : Fin M1, m1' ≠ a1 ∧ STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, row.2.2.1 m1' i, yr i)) then (1 : ℝ) else 0))]
   have hun : ∀ (row : RCB Wa U X Xr V n M1 M2 K S) (yr : Fn n Yr), (if STyp P5 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, yr i)) ∧ ∃ m1' : Fin M1, m1' ≠ a1 ∧ STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, row.2.2.1 m1' i, yr i)) then (1 : ℝ) else 0) ≤ ∑ m1' ∈ univ.erase a1, if STyp P5 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, yr i)) ∧ STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, row.2.2.1 m1' i, yr i)) then (1 : ℝ) else 0 := by
     intro row yr
     by_cases h : STyp P5 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, yr i)) ∧ ∃ m1' : Fin M1, m1' ≠ a1 ∧ STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, row.2.2.1 m1' i, yr i))
     · rcases h with ⟨hyr, m1', hne, hst⟩
       rw [if_pos ⟨hyr, m1', hne, hst⟩]
       exact le_trans (by rw [if_pos ⟨hyr, hst⟩]) (single_le_sum (f := fun m10 : Fin M1 => if STyp P5 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, yr i)) ∧ STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, row.2.2.1 m10 i, yr i)) then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hne, mem_univ _⟩))
     · rw [if_neg h]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
   calc _ ≤ ∑ m1' ∈ univ.erase a1, ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp P5 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, yr i)) ∧ STyp P4 δ₁ (fun i => (q i, row.1 i, row.2.1 k0 i, row.2.2.1 m1' i, yr i)) then (1 : ℝ) else 0) := by
         refine le_trans (sl fun row _ => ml (sl fun yr _ => sl fun y _ => ml (hun row yr) (pn fun _ => hW.1 _ _)) (hrP.1 row)) (le_of_eq ?_)
         simp_rw [ms]
         conv_lhs => arg 2; ext row; arg 2; ext yr; rw [scc]
         conv_lhs => arg 2; ext row; rw [scc]
         rw [scc]
     _ ≤ ∑ m1' ∈ univ.erase a1, (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := by
         refine sl fun m1' hm1' => ?_
         have hne : a1 ≠ m1' := (mem_erase.mp hm1').1.symm
         rw [sr2U hpW hpXr hpU hpX hKV q k0 hne a2 (fun w xr _ u' x => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P5 δ₁ (fun i => (q i, w i, xr i, yr i)) ∧ STyp P4 δ₁ (fun i => (q i, w i, xr i, u' i, yr i)) then (1 : ℝ) else 0))]
         have hsw : ∀ (w : Fn n Wa) (xr : Fn n Xr) (u : Fn n U), ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P5 δ₁ (fun i => (q i, w i, xr i, yr i)) ∧ STyp P4 δ₁ (fun i => (q i, w i, xr i, u' i, yr i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := by
           intro w xr u
           have hcm : ∑ u', pP pU (fun i => (w i, q i)) u' * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P5 δ₁ (fun i => (q i, w i, xr i, yr i)) ∧ STyp P4 δ₁ (fun i => (q i, w i, xr i, u' i, yr i)) then (1 : ℝ) else 0) = ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P5 δ₁ (fun i => (q i, w i, xr i, yr i)) then ∑ u', pP pU (fun i => (w i, q i)) u' * (if STyp P4 δ₁ (fun i => (q i, w i, xr i, u' i, yr i)) then (1 : ℝ) else 0) else 0) := by
             simp_rw [ms]; rw [scc]; refine sc fun x _ => ?_
             rw [scc]; refine sc fun yr _ => ?_; rw [scc]
             refine sc fun y _ => ?_
             by_cases hyr : STyp P5 δ₁ (fun i => (q i, w i, xr i, yr i))
             · simp only [hyr, true_and, ite_true, ms]
               refine sc fun u' _ => by ring
             · simp [hyr]
           rw [hcm]
           have hWs : ∀ x : Fn n X, ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∏ i, W (x i, xr i) (y i, yr i) = 1 := by intro x; have := rp_s1 hW n x (fun i _ => xr i); exact this
           calc _ ≤ ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := by
                 refine sl fun x _ => ml (sl fun yr _ => sl fun y _ => ml ?_ (pn fun _ => hW.1 _ _)) (pP_nn hpX.1 _ _)
                 by_cases hyr : STyp P5 δ₁ (fun i => (q i, w i, xr i, yr i))
                 · rw [if_pos hyr]; exact eE2 hW hpQ hpW hpU hpX hpXr hpV u0 yr0 hn hd1p.le q w xr yr hyr
                 · rw [if_neg hyr]; exact (rp2p _).le
             _ = (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := by simp_rw [← sm]; simp_rw [hWs, one_mul]; simp_rw [← sm]; simp_rw [pP_s1 hpX, one_mul]
         calc _ ≤ ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := sl fun w _ => ml (sl fun xr _ => ml (sl fun u _ => ml (hsw w xr u) (pP_nn hpU.1 _ _)) (pP_nn hpXr.1 _ _)) (pP_nn hpW.1 _ _)
           _ = _ := by simp [← sm, pP_s1 hpU, pP_s1 hpXr, pP_s1 hpW]
     _ = _ := by simp [sum_const, card_erase_of_mem, Fintype.card_fin]
 have hbE3 : eO (fun cb yr _ => if E3 cb yr then 1 else 0) ≤ C3 / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) + C3 / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) + (if Subsingleton V then 0 else Real.exp (-((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)))) := by
   by_cases hsub : Subsingleton V
   · have h0 : eO (fun cb yr _ => if E3 cb yr then 1 else 0) = 0 := by
       dsimp only [eO, E3]; simp [hsub]
     rw [h0, if_pos hsub, add_zero]
     have hd0 : 0 < (n : ℝ) * (1 - δ₀) * δ₀ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd0p)
     have hd1 : 0 < (n : ℝ) * (1 - δ₁) * δ₁ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd1p)
     exact add_nonneg (div_nonneg hC3_nn hd0.le) (div_nonneg hC3_nn hd1.le)
   · rw [if_neg hsub]
     dsimp only [eO, cP, bCBp, tx, rtx, E3]
     simp only [hsub, not_false_eq_true, true_and]
     rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if ∀ ks, ¬ STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks i)) then (1 : ℝ) else 0))]
     rw [srA hpW hpXr hpU hpX hKV q k0 a1 a2 (fun _ xr u x vt => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if ∀ ks, ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks i)) then (1 : ℝ) else 0))]
     exact hE3 hn hd0p hd0l rfl hd1l hq
 have hbE4 : eO (fun cb yr y => if E4 cb yr y then 1 else 0) ≤ C4 / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E4, ksH]
   rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 (pF (fun ks => STyp P3 δ₂ (fun j => (q j, row.2.2.1 a1 j, row.2.1 k0 j, yr j, row.2.2.2.2 k0 a1 ks j))) dKS) i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 a2 i, row.2.1 k0 i, y i, row.2.2.2.2 k0 a1 (pF (fun ks => STyp P3 δ₂ (fun j => (q j, row.2.2.1 a1 j, row.2.1 k0 j, yr j, row.2.2.2.2 k0 a1 ks j))) dKS) i)) then (1 : ℝ) else 0))]
   rw [srA hpW hpXr hpU hpX hKV q k0 a1 a2 (fun w xr u x vt => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS) i)) ∧ ¬ STyp P7 δ₃ (fun i => (q i, w i, u i, x i, xr i, y i, vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS) i)) then (1 : ℝ) else 0))]
   exact hE4 hn hK hS hd2p hd2l hq
 have hbE5 : eO (fun cb _ y => if E5 cb y then 1 else 0) ≤ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E5]
   rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pf δ₃ (fun i => (q i, row.1 i, y i)) ∧ ∃ k' : Fin K, k' ≠ k0 ∧ STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k' i, y i)) then (1 : ℝ) else 0))]
   have hun : ∀ (row : RCB Wa U X Xr V n M1 M2 K S) (y : Fn n Y), (if STyp Pf δ₃ (fun i => (q i, row.1 i, y i)) ∧ ∃ k' : Fin K, k' ≠ k0 ∧ STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k' i, y i)) then (1 : ℝ) else 0) ≤ ∑ k' ∈ univ.erase k0, if STyp Pf δ₃ (fun i => (q i, row.1 i, y i)) ∧ STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k' i, y i)) then (1 : ℝ) else 0 := by
     intro row y
     by_cases h : STyp Pf δ₃ (fun i => (q i, row.1 i, y i)) ∧ ∃ k' : Fin K, k' ≠ k0 ∧ STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k' i, y i))
     · rcases h with ⟨hy, k', hne, hst⟩; rw [if_pos ⟨hy, k', hne, hst⟩]
       exact le_trans (by rw [if_pos ⟨hy, hst⟩]) (single_le_sum (f := fun k0 : Fin K => if STyp Pf δ₃ (fun i => (q i, row.1 i, y i)) ∧ STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k0 i, y i)) then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hne, mem_univ _⟩))
     · rw [if_neg h]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
   calc _ ≤ ∑ k' ∈ univ.erase k0, ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pf δ₃ (fun i => (q i, row.1 i, y i)) ∧ STyp P6 δ₃ (fun i => (q i, row.1 i, row.2.1 k' i, y i)) then (1 : ℝ) else 0) := by
         refine le_trans (sl fun row _ => ml (sl fun yr _ => sl fun y _ => ml (hun row y) (pn fun _ => hW.1 _ _)) (hrP.1 row)) (le_of_eq ?_)
         simp_rw [ms]
         conv_lhs => arg 2; ext row; arg 2; ext yr; rw [scc]
         conv_lhs => arg 2; ext row; rw [scc]
         rw [scc]
     _ ≤ ∑ k' ∈ univ.erase k0, (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) := by
         refine sl fun k' hk' => ?_
         have hne : k0 ≠ k' := (mem_erase.mp hk').1.symm
         rw [sr2Xr hpW hpXr hpU hpX hKV q hne a1 a2 (fun w xr xr' _ x => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pf δ₃ (fun i => (q i, w i, y i)) ∧ STyp P6 δ₃ (fun i => (q i, w i, xr' i, y i)) then (1 : ℝ) else 0))]
         have hsw : ∀ (w : Fn n Wa) (xr : Fn n Xr), ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pf δ₃ (fun i => (q i, w i, y i)) ∧ STyp P6 δ₃ (fun i => (q i, w i, xr' i, y i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) := by
           intro w xr
           have hcm : ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pf δ₃ (fun i => (q i, w i, y i)) ∧ STyp P6 δ₃ (fun i => (q i, w i, xr' i, y i)) then (1 : ℝ) else 0) = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pf δ₃ (fun i => (q i, w i, y i)) then ∑ xr', pP pXr (fun i => (w i, q i)) xr' * (if STyp P6 δ₃ (fun i => (q i, w i, xr' i, y i)) then (1 : ℝ) else 0) else 0) := by
             simp_rw [ms]; rw [scc]; refine sc fun u _ => ?_
             rw [scc]; refine sc fun x _ => ?_; rw [scc]
             refine sc fun yr _ => ?_; rw [scc]
             refine sc fun y _ => ?_
             by_cases hy : STyp Pf δ₃ (fun i => (q i, w i, y i))
             · simp only [hy, true_and, ite_true, ms]; refine sc fun xr' _ => by ring
             · simp [hy]
           rw [hcm]
           have hWs : ∀ x : Fn n X, ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∏ i, W (x i, xr i) (y i, yr i) = 1 := fun x => rp_s1 hW n x (fun i _ => xr i)
           calc _ ≤ ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) := by
                 refine sl fun u _ => ml (sl fun x _ => ml (sl fun yr _ => sl fun y _ => ml ?_ (pn fun _ => hW.1 _ _)) (pP_nn hpX.1 _ _)) (pP_nn hpU.1 _ _)
                 by_cases hy : STyp Pf δ₃ (fun i => (q i, w i, y i))
                 · rw [if_pos hy]; exact eE5 hW hpQ hpW hpU hpX hpXr hpV xr0 y0 hn hd3p.le q w y hy
                 · rw [if_neg hy]; exact (rp2p _).le
             _ = _ := by simp_rw [← sm]; simp_rw [hWs, one_mul]; simp_rw [← sm]; simp_rw [pP_s1 hpX, one_mul]; simp_rw [← sm]; simp_rw [pP_s1 hpU, one_mul]
         calc _ ≤ ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) := sl fun w _ => ml (sl fun xr _ => ml (hsw w xr) (pP_nn hpXr.1 _ _)) (pP_nn hpW.1 _ _)
           _ = _ := by simp_rw [← sm]; simp_rw [pP_s1 hpXr, one_mul]; rw [← sm, pP_s1 hpW, one_mul]
     _ = _ := by simp [sum_const, card_erase_of_mem, Fintype.card_fin]
 have hbE6 : eO (fun cb yr y => if E6 cb yr y then 1 else 0) ≤ ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) * (K : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E6]
   have hun : ∀ (cb : CB) (yr : Fn n Yr) (y : Fn n Y), (if STyp Pg δ₃ (fun i => (q i, y i)) ∧ ∃ m1' : Fin M1, m1' ≠ a0 ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), STyp P7 δ₃ (fun i => (q i, (cb m1').1 i, (cb m1').2.2.1 a1 i, (cb m1').2.2.2.1 a1 m2' i, (cb m1').2.1 k' i, y i, (cb m1').2.2.2.2 k' a1 ((ksH (cb a0) yr).1, s') i)) then (1 : ℝ) else 0) ≤ ∑ m1' ∈ univ.erase a0, ∑ m2' : Fin M2, ∑ k' : Fin K, ∑ s' : Fin S, if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, (cb m1').1 i, (cb m1').2.2.1 a1 i, (cb m1').2.2.2.1 a1 m2' i, (cb m1').2.1 k' i, y i, (cb m1').2.2.2.2 k' a1 ((ksH (cb a0) yr).1, s') i)) then (1 : ℝ) else 0 := by
     intro cb yr y
     by_cases h : STyp Pg δ₃ (fun i => (q i, y i)) ∧ ∃ m1' : Fin M1, m1' ≠ a0 ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), STyp P7 δ₃ (fun i => (q i, (cb m1').1 i, (cb m1').2.2.1 a1 i, (cb m1').2.2.2.1 a1 m2' i, (cb m1').2.1 k' i, y i, (cb m1').2.2.2.2 k' a1 ((ksH (cb a0) yr).1, s') i))
     · rcases h with ⟨hy, m1', hne, m2', k', s', hst⟩
       rw [if_pos ⟨hy, m1', hne, m2', k', s', hst⟩]
       let F6 (m10 : Fin M1) (m20 : Fin M2) (k0 : Fin K) (s0 : Fin S) : ℝ := if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, (cb m10).1 i, (cb m10).2.2.1 a1 i, (cb m10).2.2.2.1 a1 m20 i, (cb m10).2.1 k0 i, y i, (cb m10).2.2.2.2 k0 a1 ((ksH (cb a0) yr).1, s0) i)) then 1 else 0
       have hF6_nn : ∀ m10 m20 k0 s0, 0 ≤ F6 m10 m20 k0 s0 := fun _ _ _ _ => by dsimp [F6]; split_ifs <;> norm_num
       calc (1 : ℝ) = F6 m1' m2' k' s' := by dsimp [F6]; rw [if_pos ⟨hy, hst⟩]
         _ ≤ ∑ s0 : Fin S, F6 m1' m2' k' s0 := single_le_sum (fun s0 _ => hF6_nn _ _ _ s0) (mem_univ s')
         _ ≤ ∑ k0 : Fin K, ∑ s0 : Fin S, F6 m1' m2' k0 s0 := single_le_sum (fun k0 _ => sum_nonneg fun s0 _ => hF6_nn _ _ k0 s0) (mem_univ k')
         _ ≤ ∑ m20 : Fin M2, ∑ k0 : Fin K, ∑ s0 : Fin S, F6 m1' m20 k0 s0 := single_le_sum (fun m20 _ => sum_nonneg fun k0 _ => sum_nonneg fun s0 _ => hF6_nn _ m20 k0 s0) (mem_univ m2')
         _ ≤ ∑ m10 ∈ univ.erase a0, ∑ m20 : Fin M2, ∑ k0 : Fin K, ∑ s0 : Fin S, F6 m10 m20 k0 s0 := single_le_sum (fun m10 _ => sum_nonneg fun m20 _ => sum_nonneg fun k0 _ => sum_nonneg fun s0 _ => hF6_nn m10 m20 k0 s0) (mem_erase.mpr ⟨hne, mem_univ _⟩)
     · rw [if_neg h]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
   have htm : ∀ (m1' : Fin M1), m1' ≠ a0 → ∀ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), ∑ cb : CB, (∏ m : Fin M1, rCBp pW pXr pU pX KV q (cb m)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W ((cb a0).2.2.2.1 a1 a2 i, (cb a0).2.1 k0 i) (y i, yr i)) * (if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, (cb m1').1 i, (cb m1').2.2.1 a1 i, (cb m1').2.2.2.1 a1 m2' i, (cb m1').2.1 k' i, y i, (cb m1').2.2.2.2 k' a1 ((ksH (cb a0) yr).1, s') i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) := by
     intro m1' hne m2' k' s'
     rw [sp2 (fun _ => hrP) hne.symm (fun row0 row' => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row0.2.2.2.1 a1 a2 i, row0.2.1 k0 i) (y i, yr i)) * (if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row'.1 i, row'.2.2.1 a1 i, row'.2.2.2.1 a1 m2' i, row'.2.1 k' i, y i, row'.2.2.2.2 k' a1 ((ksH row0 yr).1, s') i)) then (1 : ℝ) else 0))]
     have hinner : ∀ (row0 : RCB Wa U X Xr V n M1 M2 K S), ∑ row' : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row' * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row0.2.2.2.1 a1 a2 i, row0.2.1 k0 i) (y i, yr i)) * (if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row'.1 i, row'.2.2.1 a1 i, row'.2.2.2.1 a1 m2' i, row'.2.1 k' i, y i, row'.2.2.2.2 k' a1 ((ksH row0 yr).1, s') i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) := by
       intro row0
       have hcm : ∑ row' : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row' * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row0.2.2.2.1 a1 a2 i, row0.2.1 k0 i) (y i, yr i)) * (if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row'.1 i, row'.2.2.1 a1 i, row'.2.2.2.1 a1 m2' i, row'.2.1 k' i, y i, row'.2.2.2.2 k' a1 ((ksH row0 yr).1, s') i)) then (1 : ℝ) else 0) = ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row0.2.2.2.1 a1 a2 i, row0.2.1 k0 i) (y i, yr i)) * (if STyp Pg δ₃ (fun i => (q i, y i)) then ∑ row' : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row' * (if STyp P7 δ₃ (fun i => (q i, row'.1 i, row'.2.2.1 a1 i, row'.2.2.2.1 a1 m2' i, row'.2.1 k' i, y i, row'.2.2.2.2 k' a1 ((ksH row0 yr).1, s') i)) then (1 : ℝ) else 0) else 0) := by
         simp_rw [ms]; rw [scc]; refine sc fun yr _ => ?_
         rw [scc]; refine sc fun y _ => ?_
         by_cases hy : STyp Pg δ₃ (fun i => (q i, y i))
         · simp only [hy, true_and, ite_true, ms]; refine sc fun row' _ => by ring
         · simp [hy]
       rw [hcm]
       have hWs := rp_s1 hW n (row0.2.2.2.1 a1 a2) (fun i _ => row0.2.1 k0 i)
       calc _ ≤ ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row0.2.2.2.1 a1 a2 i, row0.2.1 k0 i) (y i, yr i)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) := by
             refine sl fun yr _ => sl fun y _ => ml ?_ (pn fun _ => hW.1 _ _)
             by_cases hy : STyp Pg δ₃ (fun i => (q i, y i))
             · rw [if_pos hy]
               rw [srA hpW hpXr hpU hpX hKV q k' a1 m2' (fun w' xr' u' x' vt' => if STyp P7 δ₃ (fun i => (q i, w' i, u' i, x' i, xr' i, y i, vt' ((ksH row0 yr).1, s') i)) then (1 : ℝ) else 0)]
               have hvt_one : ∀ (w' : Fn n Wa) (xr' : Fn n Xr) (u' : Fn n U) (x' : Fn n X), ∑ vt' : VT K S n V, (∏ ks, pP KV (fun i => (u' i, xr' i, q i)) (vt' ks)) * (if STyp P7 δ₃ (fun i => (q i, w' i, u' i, x' i, xr' i, y i, vt' ((ksH row0 yr).1, s') i)) then (1 : ℝ) else 0) = ∑ v', pP KV (fun i => (u' i, xr' i, q i)) v' * (if STyp P7 δ₃ (fun i => (q i, w' i, u' i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0) := fun w' xr' u' x' => sp1 (fun _ => ⟨pP_nn hKV.1 _, pP_s1 hKV _⟩) ((ksH row0 yr).1, s') (fun v' => if STyp P7 δ₃ (fun i => (q i, w' i, u' i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0)
               simp_rw [hvt_one]
               exact eE6 hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 xr0 w0 u0 hn hd3p.le q y hy
             · rw [if_neg hy]; exact (rp2p _).le
         _ = _ := by simp_rw [← sm]; simp_rw [hWs, one_mul]
     calc _ ≤ ∑ row0, rCBp pW pXr pU pX KV q row0 * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) := sl fun row0 _ => ml (hinner row0) (hrP.1 row0)
       _ = _ := by rw [← sm, hrP.2, one_mul]
   calc _ ≤ ∑ m1' ∈ univ.erase a0, ∑ m2' : Fin M2, ∑ k' : Fin K, ∑ s' : Fin S, ∑ cb : CB, (∏ m : Fin M1, rCBp pW pXr pU pX KV q (cb m)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W ((cb a0).2.2.2.1 a1 a2 i, (cb a0).2.1 k0 i) (y i, yr i)) * (if STyp Pg δ₃ (fun i => (q i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, (cb m1').1 i, (cb m1').2.2.1 a1 i, (cb m1').2.2.2.1 a1 m2' i, (cb m1').2.1 k' i, y i, (cb m1').2.2.2.2 k' a1 ((ksH (cb a0) yr).1, s') i)) then (1 : ℝ) else 0) := by
         refine le_trans (sl fun cb _ => ml (sl fun yr _ => sl fun y _ => ml (hun cb yr y) (pn fun _ => hW.1 _ _)) (hcP.1 cb)) (le_of_eq ?_)
         simp_rw [ms]
         have hmv : ∀ (α : Type) [Fintype α] (s : Finset α) (f : CB → (Fn n Yr) → (Fn n Y) → α → ℝ), (∑ cb, ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∑ a ∈ s, f cb yr y a) = ∑ a ∈ s, ∑ cb, ∑ yr : Fn n Yr, ∑ y : Fn n Y, f cb yr y a := by
           intro α _ s f
           conv_lhs => arg 2; ext cb; arg 2; ext yr; rw [scc]
           conv_lhs => arg 2; ext cb; rw [scc]
           rw [scc]
         rw [hmv _ (univ.erase a0)]
         refine sc fun m1' _ => ?_
         rw [hmv _ univ]
         refine sc fun m2' _ => ?_
         rw [hmv _ univ]
         refine sc fun k' _ => ?_
         rw [hmv _ univ]
     _ ≤ ∑ m1' ∈ univ.erase a0, ∑ _m2' : Fin M2, ∑ _k' : Fin K, ∑ _s' : Fin S, (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) := sl fun m1' hm1' => sl fun m2' _ => sl fun k' _ => sl fun s' _ => htm m1' (mem_erase.mp hm1').1 m2' k' s'
     _ = _ := by simp [sum_const, card_erase_of_mem, Fintype.card_fin]; ring
 have hbE7as : eO (fun cb yr y => if E7s cb yr y then 1 else 0) ≤ ((M2 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E7s]
   rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp P9 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.2 k0 a1 (ksH row yr) i, y i)) ∧ ∃ m2' : Fin M2, m2' ≠ a2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (ksH row yr) i)) then (1 : ℝ) else 0))]
   have hun : ∀ (row : RCB Wa U X Xr V n M1 M2 K S) (yr : Fn n Yr) (y : Fn n Y), (if STyp P9 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.2 k0 a1 (ksH row yr) i, y i)) ∧ ∃ m2' : Fin M2, m2' ≠ a2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (ksH row yr) i)) then (1 : ℝ) else 0) ≤ ∑ m2' ∈ univ.erase a2, if STyp P9 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.2 k0 a1 (ksH row yr) i, y i)) ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (ksH row yr) i)) then (1 : ℝ) else 0 := by
     intro row yr y
     by_cases h : STyp P9 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.2 k0 a1 (ksH row yr) i, y i)) ∧ ∃ m2' : Fin M2, m2' ≠ a2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (ksH row yr) i))
     · rcases h with ⟨hvy, m2', hne, hst⟩; rw [if_pos ⟨hvy, m2', hne, hst⟩]
       exact le_trans (by rw [if_pos ⟨hvy, hst⟩]) (single_le_sum (f := fun m20 : Fin M2 => if STyp P9 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.2 k0 a1 (ksH row yr) i, y i)) ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m20 i, y i, row.2.2.2.2 k0 a1 (ksH row yr) i)) then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hne, mem_univ _⟩))
     · rw [if_neg h]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
   calc _ ≤ ∑ m2' ∈ univ.erase a2, ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp P9 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.2 k0 a1 (ksH row yr) i, y i)) ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (ksH row yr) i)) then (1 : ℝ) else 0) := by
         refine le_trans (sl fun row _ => ml (sl fun yr _ => sl fun y _ => ml (hun row yr y) (pn fun _ => hW.1 _ _)) (hrP.1 row)) (le_of_eq ?_)
         simp_rw [ms]
         conv_lhs => arg 2; ext row; arg 2; ext yr; rw [scc]
         conv_lhs => arg 2; ext row; rw [scc]
         rw [scc]
     _ ≤ ∑ m2' ∈ univ.erase a2, (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) := by
         refine sl fun m2' hm2' => ?_
         have hne : a2 ≠ m2' := (mem_erase.mp hm2').1.symm
         rw [sr2X hpW hpXr hpU hpX hKV q k0 a1 hne (fun _ xr u x x' vt => ∑ yr : Fn n Yr, ∑ y : Fn n Y,
           let vh := vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS)
           (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P9 δ₃ (fun i => (q i, u i, xr i, vh i, y i)) ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vh i)) then (1 : ℝ) else 0))]
         have hsw : ∀ (xr : Fn n Xr) (u : Fn n U) (x : Fn n X), (∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (let vh := vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS); (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P9 δ₃ (fun i => (q i, u i, xr i, vh i, y i)) ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vh i)) then (1 : ℝ) else 0))) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) := by
           intro xr u x
           have hcm : (∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (let vh := vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS); (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp P9 δ₃ (fun i => (q i, u i, xr i, vh i, y i)) ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vh i)) then (1 : ℝ) else 0))) = ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (let vh := vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS); (if STyp P9 δ₃ (fun i => (q i, u i, xr i, vh i, y i)) then ∑ x', pP pX (fun i => (u i, q i)) x' * (if STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vh i)) then (1 : ℝ) else 0) else 0)) := by
             simp_rw [ms]; rw [scc]; refine sc fun vt _ => ?_
             rw [scc]; refine sc fun yr _ => ?_; rw [scc]
             refine sc fun y _ => ?_
             by_cases hvy : STyp P9 δ₃ (fun i => (q i, u i, xr i, vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS) i, y i))
             · simp only [hvy, true_and, ite_true, ms]; refine sc fun x' _ => by ring
             · simp [hvy]
           rw [hcm]
           have hWs : ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∏ i, W (x i, xr i) (y i, yr i) = 1 := rp_s1 hW n x (fun i _ => xr i)
           have hv1 : ∑ vt : VT K S n V, ∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks) = 1 := by
             rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (u i, xr i, q i)) v)]
             exact p1 fun ks _ => pP_s1 hKV _
           calc _ ≤ ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) := by
                 refine sl fun vt _ => ml (sl fun yr _ => sl fun y _ => ml ?_ (pn fun _ => hW.1 _ _)) (pn fun _ => pP_nn hKV.1 _ _)
                 dsimp only
                 by_cases hvy : STyp P9 δ₃ (fun i => (q i, u i, xr i, vt (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS) i, y i))
                 · rw [if_pos hvy]; exact eE7as hW hpQ hpW hpU hpX hpXr hpV x0 v0 y0 hn hd3p.le q u xr _ y hvy
                 · rw [if_neg hvy]; exact (rp2p _).le
             _ = _ := by
               simp_rw [← sm, hWs, one_mul]
               rw [hv1, one_mul]
         calc _ ≤ ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) := sl fun w _ => ml (sl fun xr _ => ml (sl fun u _ => ml (sl fun x _ => ml (hsw xr u x) (pP_nn hpX.1 _ _)) (pP_nn hpU.1 _ _)) (pP_nn hpXr.1 _ _)) (pP_nn hpW.1 _ _)
           _ = _ := by simp [← sm, pP_s1 hpX, pP_s1 hpU, pP_s1 hpXr, pP_s1 hpW]
     _ = _ := by simp [sum_const, card_erase_of_mem, Fintype.card_fin]
 have hbE7ad : eO (fun cb yr y => if E7d cb yr y then 1 else 0) ≤ ((M2 - 1 : ℕ) : ℝ) * (if S = 1 then 0 else (S : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) := by
   by_cases hS1 : S = 1
   · have h0 : eO (fun cb yr y => if E7d cb yr y then 1 else 0) = 0 := by
       dsimp only [eO, E7d]
       refine sz0 fun cb => mul_eq_zero_of_right _ (sz0 fun yr => sz0 fun y => mul_eq_zero_of_right _ (if_neg fun h => ?_))
       rcases h with ⟨_, _, _, s', _, hsne, _⟩
       exact hsne (Fin.ext (by omega))
     rw [h0, if_pos hS1]; simp
   · rw [if_neg hS1]
     dsimp only [eO, cP, bCBp, tx, rtx, E7d]
     rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pa δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, y i)) ∧ (∃ ks, STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks i))) ∧ ∃ (m2' : Fin M2) (s' : Fin S), m2' ≠ a2 ∧ s' ≠ (ksH row yr).2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0))]
     have hun : ∀ (row : RCB Wa U X Xr V n M1 M2 K S) (yr : Fn n Yr) (y : Fn n Y), (if STyp Pa δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, y i)) ∧ (∃ ks, STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks i))) ∧ ∃ (m2' : Fin M2) (s' : Fin S), m2' ≠ a2 ∧ s' ≠ (ksH row yr).2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0) ≤ ∑ m2' ∈ univ.erase a2, if STyp Pa δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, y i)) ∧ (∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (kh.1, s') i))) then (1 : ℝ) else 0 := by
       intro row yr y
       by_cases h : STyp Pa δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, y i)) ∧ (∃ ks, STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks i))) ∧ ∃ (m2' : Fin M2) (s' : Fin S), m2' ≠ a2 ∧ s' ≠ (ksH row yr).2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 ((ksH row yr).1, s') i))
       · rcases h with ⟨hy, hex, m2', s', hne, hsne, hst⟩
         rw [if_pos ⟨hy, hex, m2', s', hne, hsne, hst⟩]
         have hspec := pF_s (fun ks : Fin K × Fin S => STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks i))) dKS hex
         exact le_trans (by rw [if_pos ⟨hy, ksH row yr, s', hspec, hsne, hst⟩]) (single_le_sum (f := fun m20 : Fin M2 => if STyp Pa δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, y i)) ∧ (∃ (kh : Fin K × Fin S) (s0 : Fin S), (STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks' i))) ∧ s0 ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m20 i, y i, row.2.2.2.2 k0 a1 (kh.1, s0) i))) then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hne, mem_univ _⟩))
       · rw [if_neg h]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
     calc _ ≤ ∑ m2' ∈ univ.erase a2, ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pa δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, y i)) ∧ (∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, yr i, row.2.2.2.2 k0 a1 ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, row.2.2.1 a1 i, row.2.1 k0 i, row.2.2.2.1 a1 m2' i, y i, row.2.2.2.2 k0 a1 (kh.1, s') i))) then (1 : ℝ) else 0) := by
           refine le_trans (sl fun row _ => ml (sl fun yr _ => sl fun y _ => ml (hun row yr y) (pn fun _ => hW.1 _ _)) (hrP.1 row)) (le_of_eq ?_)
           simp_rw [ms]
           conv_lhs => arg 2; ext row; arg 2; ext yr; rw [scc]
           conv_lhs => arg 2; ext row; rw [scc]
           rw [scc]
       _ ≤ ∑ m2' ∈ univ.erase a2, (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) := by
           refine sl fun m2' hm2' => ?_
           have hne : a2 ≠ m2' := (mem_erase.mp hm2').1.symm
           rw [sr2X hpW hpXr hpU hpX hKV q k0 a1 hne (fun _ xr u x x' vt => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pa δ₃ (fun i => (q i, u i, xr i, y i)) ∧ (∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vt (kh.1, s') i))) then (1 : ℝ) else 0))]
           have hsw : ∀ (xr : Fn n Xr) (u : Fn n U) (x : Fn n X), ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pa δ₃ (fun i => (q i, u i, xr i, y i)) ∧ (∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vt (kh.1, s') i))) then (1 : ℝ) else 0) ≤ (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) := by
             intro xr u x
             have hcm : ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pa δ₃ (fun i => (q i, u i, xr i, y i)) ∧ (∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vt (kh.1, s') i))) then (1 : ℝ) else 0) = ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pa δ₃ (fun i => (q i, u i, xr i, y i)) then ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * (if ∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vt (kh.1, s') i)) then (1 : ℝ) else 0) else 0) := by
               simp_rw [ms]
               conv_lhs => arg 2; ext x'; rw [scc]
               rw [scc]
               refine sc fun yr _ => ?_
               conv_lhs => arg 2; ext x'; rw [scc]
               rw [scc]
               refine sc fun y _ => ?_
               by_cases hy : STyp Pa δ₃ (fun i => (q i, u i, xr i, y i))
               · simp only [hy, true_and, ite_true, ms]
                 refine sc fun x' _ => sc fun vt _ => by ring
               · simp [hy]
             rw [hcm]
             have hWs := rp_s1 hW n x (fun i _ => xr i)
             calc _ ≤ ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * ((S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2))) := by
                   refine sl fun yr _ => sl fun y _ => ml ?_ (pn fun _ => hW.1 _ _)
                   by_cases hy : STyp Pa δ₃ (fun i => (q i, u i, xr i, y i))
                   · rw [if_pos hy]
                     have hbin : ∀ x' : Fn n X, ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * (if ∃ (kh : Fin K × Fin S) (s' : Fin S), (STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt kh i)) ∧ ∀ ks' : Fin K × Fin S, (finProdFinEquiv ks').1 < (finProdFinEquiv kh).1 → ¬ STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, vt ks' i))) ∧ s' ≠ kh.2 ∧ STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, vt (kh.1, s') i)) then (1 : ℝ) else 0) ≤ (S : ℝ) * (∑ v', pP KV (fun i => (u i, xr i, q i)) v' * (if STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then (1 : ℝ) else 0)) := by
                       intro x'
                       let qb : ℝ := ∑ v' : Fn n V, if STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then pP KV (fun i => (u i, xr i, q i)) v' else 0
                       have hqb_eq : qb = ∑ v', pP KV (fun i => (u i, xr i, q i)) v' * (if STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then (1 : ℝ) else 0) := sc fun v' _ => by split_ifs <;> ring
                       rw [← hqb_eq]
                       exact fo_bb (fun _ => ⟨pP_nn hKV.1 _, pP_s1 hKV _⟩) (fun _ v => STyp P3 δ₂ (fun i => (q i, u i, xr i, yr i, v i))) (fun _ v => STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, v i))) (sum_nonneg fun v' _ => by split_ifs; exact pP_nn hKV.1 _ _; exact le_rfl) (fun _ => le_rfl)
                     calc ∑ x', pP pX (fun i => (u i, q i)) x' * _ ≤ ∑ x', pP pX (fun i => (u i, q i)) x' * ((S : ℝ) * ∑ v', pP KV (fun i => (u i, xr i, q i)) v' * (if STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then (1 : ℝ) else 0)) := sl fun x' _ => ml (hbin x') (pP_nn hpX.1 _ _)
                       _ = (S : ℝ) * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ v', pP KV (fun i => (u i, xr i, q i)) v' * (if STyp P8 δ₃ (fun i => (q i, u i, xr i, x' i, y i, v' i)) then (1 : ℝ) else 0) := by rw [ms]; refine sc fun x' _ => by ring
                       _ ≤ (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) := ml (eE7ad hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 hn hd3p.le q u xr y hy) (ncn S)
                   · rw [if_neg hy]; exact mn (ncn S) (rp2p _).le
               _ = _ := by simp_rw [← sm]; simp_rw [hWs, one_mul]
           calc _ ≤ ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ((S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2))) := sl fun w _ => ml (sl fun xr _ => ml (sl fun u _ => ml (sl fun x _ => ml (hsw xr u x) (pP_nn hpX.1 _ _)) (pP_nn hpU.1 _ _)) (pP_nn hpXr.1 _ _)) (pP_nn hpW.1 _ _)
             _ = _ := by simp [← sm, pP_s1 hpX, pP_s1 hpU, pP_s1 hpXr, pP_s1 hpW]
       _ = _ := by simp [sum_const, card_erase_of_mem, Fintype.card_fin]; ring
 have hbE7b : eO (fun cb yr y => if E7b cb yr y then 1 else 0) ≤ ((M2 - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := by
   dsimp only [eO, cP, bCBp, tx, rtx, E7b]
   rw [sp1 (fun _ => hrP) a0 (fun row => ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), m2' ≠ a2 ∧ k' ≠ k0 ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m2' i, row.2.1 k' i, y i, row.2.2.2.2 k' a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0))]
   have hun : ∀ (row : RCB Wa U X Xr V n M1 M2 K S) (yr : Fn n Yr) (y : Fn n Y), (if STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), m2' ≠ a2 ∧ k' ≠ k0 ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m2' i, row.2.1 k' i, y i, row.2.2.2.2 k' a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0) ≤ ∑ m2' ∈ univ.erase a2, ∑ k' ∈ univ.erase k0, ∑ s' : Fin S, if STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m2' i, row.2.1 k' i, y i, row.2.2.2.2 k' a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0 := by
     intro row yr y
     by_cases h : STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ ∃ (m2' : Fin M2) (k' : Fin K) (s' : Fin S), m2' ≠ a2 ∧ k' ≠ k0 ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m2' i, row.2.1 k' i, y i, row.2.2.2.2 k' a1 ((ksH row yr).1, s') i))
     · rcases h with ⟨hy, m2', k', s', hm2, hk, hst⟩; rw [if_pos ⟨hy, m2', k', s', hm2, hk, hst⟩]
       let F7 (m20 : Fin M2) (k0 : Fin K) (s0 : Fin S) : ℝ := if STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m20 i, row.2.1 k0 i, y i, row.2.2.2.2 k0 a1 ((ksH row yr).1, s0) i)) then 1 else 0
       have hF7_nn : ∀ m20 k0 s0, 0 ≤ F7 m20 k0 s0 := fun _ _ _ => by dsimp [F7]; split_ifs <;> norm_num
       calc (1 : ℝ) = F7 m2' k' s' := by dsimp [F7]; rw [if_pos ⟨hy, hst⟩]
         _ ≤ ∑ s0 : Fin S, F7 m2' k' s0 := single_le_sum (fun s0 _ => hF7_nn _ _ s0) (mem_univ s')
         _ ≤ ∑ k0 ∈ univ.erase k0, ∑ s0 : Fin S, F7 m2' k0 s0 := single_le_sum (fun k0 _ => sum_nonneg fun s0 _ => hF7_nn _ k0 s0) (mem_erase.mpr ⟨hk, mem_univ _⟩)
         _ ≤ ∑ m20 ∈ univ.erase a2, ∑ k0 ∈ univ.erase k0, ∑ s0 : Fin S, F7 m20 k0 s0 := single_le_sum (fun m20 _ => sum_nonneg fun k0 _ => sum_nonneg fun s0 _ => hF7_nn m20 k0 s0) (mem_erase.mpr ⟨hm2, mem_univ _⟩)
     · rw [if_neg h]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
   have htm : ∀ (m2' : Fin M2), m2' ≠ a2 → ∀ (k' : Fin K), k' ≠ k0 → ∀ (s' : Fin S), ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m2' i, row.2.1 k' i, y i, row.2.2.2.2 k' a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := by
     intro m2' hm2 k' hk s'
     rw [srOX hpW hpXr hpU hpX hKV q hk.symm a1 hm2.symm (fun w xr xr' u x x' vt vt' => ∑ yr : Fn n Yr, ∑ y : Fn n Y,
       let k_h := (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS).1
       (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pb δ₃ (fun i => (q i, w i, u i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, vt' (k_h, s') i)) then (1 : ℝ) else 0))]
     have hsw : ∀ (w : Fn n Wa) (xr : Fn n Xr), (∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ vt' : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (let k_h := (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS).1; (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pb δ₃ (fun i => (q i, w i, u i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, vt' (k_h, s') i)) then (1 : ℝ) else 0))) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := by
       intro w xr
       have hcm : (∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ vt' : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (let k_h := (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS).1; (∏ i, W (x i, xr i) (y i, yr i)) * (if STyp Pb δ₃ (fun i => (q i, w i, u i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, vt' (k_h, s') i)) then (1 : ℝ) else 0))) = ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (let k_h := (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS).1; (if STyp Pb δ₃ (fun i => (q i, w i, u i, y i)) then ∑ xr', pP pXr (fun i => (w i, q i)) xr' * ∑ x', pP pX (fun i => (u i, q i)) x' * ∑ vt' : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * (if STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, vt' (k_h, s') i)) then (1 : ℝ) else 0) else 0)) := by
         conv_lhs => simp only [ms]
         conv_rhs => simp only [ms]
         rw [scc]; refine sc fun u _ => ?_
         rw [scc]; refine sc fun x _ => ?_
         conv_lhs => arg 2; ext xr'; rw [scc]
         rw [scc]; refine sc fun vt _ => ?_
         conv_lhs => arg 2; ext xr'; arg 2; ext x'; rw [scc]
         conv_lhs => arg 2; ext xr'; rw [scc]
         rw [scc]; refine sc fun yr _ => ?_
         conv_lhs => arg 2; ext xr'; arg 2; ext x'; rw [scc]
         conv_lhs => arg 2; ext xr'; rw [scc]
         rw [scc]; refine sc fun y _ => ?_
         by_cases hy : STyp Pb δ₃ (fun i => (q i, w i, u i, y i))
         · simp only [hy, true_and, ite_true, ms]
           refine sc fun xr' _ => sc fun x' _ => sc fun vt' _ => by ring
         · simp [hy]
       rw [hcm]
       have hWs : ∀ x : Fn n X, ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∏ i, W (x i, xr i) (y i, yr i) = 1 := fun x => rp_s1 hW n x (fun i _ => xr i)
       have hv1 : ∀ u : Fn n U, ∑ vt : VT K S n V, ∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks) = 1 := fun u => by
         rw [← Fintype.prod_sum (fun ks v => pP KV (fun i => (u i, xr i, q i)) v)]
         exact p1 fun ks _ => pP_s1 hKV _
       calc _ ≤ ∑ u, pP pU (fun i => (w i, q i)) u * ∑ x, pP pX (fun i => (u i, q i)) x * ∑ vt : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr i, q i)) (vt ks)) * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (x i, xr i) (y i, yr i)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := by
             refine sl fun u _ => ml (sl fun x _ => ml (sl fun vt _ => ml (sl fun yr _ => sl fun y _ => ml ?_ (pn fun _ => hW.1 _ _)) (pn fun _ => pP_nn hKV.1 _ _)) (pP_nn hpX.1 _ _)) (pP_nn hpU.1 _ _)
             dsimp only
             by_cases hy : STyp Pb δ₃ (fun i => (q i, w i, u i, y i))
             · rw [if_pos hy]
               let k_h := (pF (fun ks => STyp P3 δ₂ (fun j => (q j, u j, xr j, yr j, vt ks j))) dKS).1
               have hvt1 : ∀ (xr' : Fn n Xr) (x' : Fn n X), ∑ vt' : VT K S n V, (∏ ks, pP KV (fun i => (u i, xr' i, q i)) (vt' ks)) * (if STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, vt' (k_h, s') i)) then (1 : ℝ) else 0) = ∑ v', pP KV (fun i => (u i, xr' i, q i)) v' * (if STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0) := fun xr' x' => sp1 (fun _ => ⟨pP_nn hKV.1 _, pP_s1 hKV _⟩) (k_h, s') (fun v' => if STyp P7 δ₃ (fun i => (q i, w i, u i, x' i, xr' i, y i, v' i)) then (1 : ℝ) else 0)
               dsimp only [k_h] at hvt1
               simp_rw [hvt1]
               exact eE7b hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 xr0 hn hd3p.le q w u y hy
             · rw [if_neg hy]; exact (rp2p _).le
         _ = _ := by simp only [← sm, hWs, hv1, pP_s1 hpX, pP_s1 hpU, one_mul]
     calc _ ≤ ∑ w, pP pW q w * ∑ xr, pP pXr (fun i => (w i, q i)) xr * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := sl fun w _ => ml (sl fun xr _ => ml (hsw w xr) (pP_nn hpXr.1 _ _)) (pP_nn hpW.1 _ _)
       _ = _ := by simp_rw [← sm]; simp_rw [pP_s1 hpXr, one_mul]; rw [← sm, pP_s1 hpW, one_mul]
   calc _ ≤ ∑ m2' ∈ univ.erase a2, ∑ k' ∈ univ.erase k0, ∑ s' : Fin S, ∑ row : RCB Wa U X Xr V n M1 M2 K S, rCBp pW pXr pU pX KV q row * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (∏ i, W (row.2.2.2.1 a1 a2 i, row.2.1 k0 i) (y i, yr i)) * (if STyp Pb δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, y i)) ∧ STyp P7 δ₃ (fun i => (q i, row.1 i, row.2.2.1 a1 i, row.2.2.2.1 a1 m2' i, row.2.1 k' i, y i, row.2.2.2.2 k' a1 ((ksH row yr).1, s') i)) then (1 : ℝ) else 0) := by
         refine le_trans (sl fun row _ => ml (sl fun yr _ => sl fun y _ => ml (hun row yr y) (pn fun _ => hW.1 _ _)) (hrP.1 row)) (le_of_eq ?_)
         simp_rw [ms]
         have hmv : ∀ (α : Type) [Fintype α] (s : Finset α) (f : RCB Wa U X Xr V n M1 M2 K S → (Fn n Yr) → (Fn n Y) → α → ℝ), (∑ row, ∑ yr : Fn n Yr, ∑ y : Fn n Y, ∑ a ∈ s, f row yr y a) = ∑ a ∈ s, ∑ row, ∑ yr : Fn n Yr, ∑ y : Fn n Y, f row yr y a := by
           intro α _ s f
           conv_lhs => arg 2; ext row; arg 2; ext yr; rw [scc]
           conv_lhs => arg 2; ext row; rw [scc]
           rw [scc]
         rw [hmv _ (univ.erase a2)]
         refine sc fun m2' _ => ?_
         rw [hmv _ (univ.erase k0)]
         refine sc fun k' _ => ?_
         rw [hmv _ univ]
     _ ≤ ∑ m2' ∈ univ.erase a2, ∑ k' ∈ univ.erase k0, ∑ _s' : Fin S, (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) := sl fun m2' hm2' => sl fun k' hk' => sl fun s' _ => htm m2' (mem_erase.mp hm2').1 k' (mem_erase.mp hk').1 s'
     _ = _ := by simp [sum_const, card_erase_of_mem, Fintype.card_fin]; ring
 have hd0 : 0 < (n : ℝ) * (1 - δ₀) * δ₀ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd0p)
 have hd1 : 0 < (n : ℝ) * (1 - δ₁) * δ₁ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd1p)
 have hd2 : 0 < (n : ℝ) * (1 - δ₂) * δ₂ ^ 2 := mul_pos (mul_pos (ncp.mpr hn) (by linarith)) (sq_pos_of_pos hd2p)
 have hC1_le : (C1 + C3) / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) ≤ (C1 + C3 + C4) / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) := div_le_div_of_nonneg_right (by linarith) hd0.le
 have hC3_le : C3 / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) ≤ (C1 + C3 + C4) / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) := div_le_div_of_nonneg_right (by linarith) hd1.le
 have hC4_le : C4 / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) ≤ (C1 + C3 + C4) / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) := div_le_div_of_nonneg_right (by linarith) hd2.le
 have hadd0 : C1 / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) + C3 / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) = (C1 + C3) / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) := (add_div _ _ _).symm
 linarith
set_option maxHeartbeats 2500000 in
lemma sb_rc {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) {R1 R2 η : ℝ} (h1n : 0 ≤ R1) (h2n : 0 ≤ R2) (hη : 0 < η) (hVc : Subsingleton V ∨ (0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) ∧ 0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)))) (hR1l : R1 = 0 ∨ R1 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV))) (hRsl : R1 + R2 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) (thm7Joint W pQ pW pU pX pXr pV)) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV))) (hR2l1 : R2 = 0 ∨ R2 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV))) (hR2l2 : R2 = 0 ∨ R2 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV))) : ∃ N0 : ℕ, 0 < N0 ∧ ∀ n ≥ N0,
     let M1 := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R1)))
     let M2 := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R2)))
     ∃ (K : ℕ) (_ : 0 < K) (CB : Type) (_ : Fintype CB) (cP : CB → ℝ) (_ : iP cP) (tx : CB → Fin M1 → Fin M1 → Fin M2 → Fn n X) (rtx : CB → Fin M1 → Fin K → Fn n Xr) (rE : CB → Fin M1 → Fin K → (Fn n Yr) → Fin M1 × Fin K) (dec1 : CB → Fin M1 → Fin K → (Fn n Y) → Fin M1 × Fin M2) (dec2 : CB → Fin M1 → (Fn n Y) → Fin K), ∀ (a0 : Fin M1) (k0 : Fin K) (a1 : Fin M1) (a2 : Fin M2), ∑ cb : CB, cP cb * ∑ yr : Fn n Yr, ∑ y : Fn n Y, (if (rE cb a0 k0 yr).1 = a1 ∧ dec1 cb a1 (rE cb a0 k0 yr).2 y = (a0, a2) ∧ dec2 cb a0 y = k0 then (0 : ℝ) else ∏ i : Fin n, W (tx cb a0 a1 a2 i, rtx cb a0 k0 i) (y i, yr i)) ≤ η := by
 have : Nonempty Q := iP_ne hpQ
 have : Nonempty Wa := iK_ne hpW
 have : Nonempty U := iK_ne hpU
 have : Nonempty X := iK_ne hpX
 have : Nonempty Xr := iK_ne hpXr
 have : Nonempty (Y × Yr) := iK_ne hW
 obtain ⟨w0⟩ := ‹Nonempty Wa›
 obtain ⟨u0⟩ := ‹Nonempty U›
 obtain ⟨x0⟩ := ‹Nonempty X›
 obtain ⟨xr0⟩ := ‹Nonempty Xr›
 obtain ⟨⟨y0, yr0⟩⟩ := ‹Nonempty (Y × Yr)›
 have : Nonempty Yr := ⟨yr0⟩
 have : Nonempty V := iK_ne hpV
 obtain ⟨v0⟩ := ‹Nonempty V›
 let J := thm7Joint W pQ pW pU pX pXr pV
 have hJ : iP J := t7Pmf hW hpQ hpW hpU hpX hpXr hpV
 let KV := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.1, t.2.2.2.2.1, t.1), t.2.2.2.2.2.2.2)) J) v0
 have hKV : iK KV := cK_K (pPmf _ hJ) v0
 let IUYr := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) J)
 let IVYr := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) J)
 let IXrY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J)
 let IXXY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) J)
 let IYVf := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
 let IXVY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J)
 let IYVc := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
 have hIVn : 0 ≤ IVYr := cmi_nn (pPmf _ hJ)
 have hIVg : IYVc ≤ IVYr := t7_ige hW hpQ hpW hpU hpX hpXr hpV
 let Pc := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.2.2.1)) J
 let K_U : (Q × Wa × Xr) → U → ℝ := fun s a => pU (s.2.1, s.1) a
 let KYr2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
 let KUYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.2.2.1))) J) (u0, yr0)
 let P2 := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.1, t.2.2.2.2.1)) J
 let KV' : (Q × U × Xr) → V → ℝ := fun s v => KV (s.2.1, s.2.2, s.1) v
 let KYr3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.2.1)) J) yr0
 let KVYr := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1))) J) (v0, yr0)
 let Pe := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1)) J
 let K_Xr : (Q × Wa) → Xr → ℝ := fun s a => pXr (s.2, s.1) a
 let KY5 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), t.2.2.2.2.2.1)) J) y0
 let KXrY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1), (t.2.2.2.2.1, t.2.2.2.2.2.1))) J) (xr0, y0)
 let Kc1 : Q → (Wa × U × X × Xr × V) → ℝ := fun q0 s => pW q0 s.1 * pU (s.1, q0) s.2.1 * pX (s.2.1, q0) s.2.2.1 * pXr (s.1, q0) s.2.2.2.1 * KV (s.2.1, s.2.2.2.1, q0) s.2.2.2.2
 let K_Y1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.2.2.2.2.1)) J) y0
 let K_J1 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, ((t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((w0, u0, x0, xr0, v0), y0)
 let K_X : (Q × U × Xr) → X → ℝ := fun s a => pX (s.2.1, s.1) a
 let K_VY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))) J) (v0, y0)
 let KXVY := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1)))) J) (x0, (v0, y0))
 let Kc2 : (Q × U × Xr) → (X × V) → ℝ := fun s xv => pX (s.2.1, s.1) xv.1 * KV (s.2.1, s.2.2, s.1) xv.2
 let KY2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) J) y0
 let KJ2 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.2.1, t.2.2.2.2.1), ((t.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, v0), y0)
 let Pd := push (fun t : T8 Q Wa U X Xr Y Yr V => (t.1, t.2.1, t.2.2.1)) J
 let Kc3 : (Q × Wa × U) → (X × Xr × V) → ℝ := fun s xxrv => pX (s.2.2, s.1) xxrv.1 * pXr (s.2.1, s.1) xxrv.2.1 * KV (s.2.2, xxrv.2.1, s.1) xxrv.2.2
 let K_Y3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2.2.1)) J) y0
 let K_J3 := cK (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.1, t.2.1, t.2.2.1), ((t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2), t.2.2.2.2.2.1))) J) ((x0, xr0, v0), y0)
 obtain ⟨he2, he3, he5, he7s⟩ := t7_eo hW hpQ hpW hpU hpX hpXr hpV u0 x0 xr0 y0 yr0 v0
 obtain ⟨he6, he7d, he7b⟩ := t7_e1 hW hpQ hpW hpU hpX hpXr hpV y0 v0 x0 xr0 w0 u0
 let g_c1 : ℝ := (IXXY - IYVf) - (R1 + R2)
 let g_E2 : ℝ := if R1 = 0 then 1 else IUYr - R1
 let g_E7a : ℝ := if R2 = 0 then 1 else IXVY - R2
 let g_E7b : ℝ := if R2 = 0 then 1 else (IXVY + IXrY - IYVc) - R2
 let g_XrY : ℝ := if Subsingleton V then 1 else IXrY
 let g_Vcond : ℝ := if Subsingleton V then 1 else IXVY + IXrY - IYVc
 have hgc1p : 0 < g_c1 := sub_pos.mpr hRsl
 have hge2p : 0 < g_E2 := by dsimp [g_E2]; split_ifs with h; norm_num; exact sub_pos.mpr (hR1l.resolve_left h)
 have hg7ap : 0 < g_E7a := by dsimp [g_E7a]; split_ifs with h; norm_num; exact sub_pos.mpr (hR2l1.resolve_left h)
 have hg7bp : 0 < g_E7b := by dsimp [g_E7b]; split_ifs with h; norm_num; exact sub_pos.mpr (hR2l2.resolve_left h)
 have hgxp : 0 < g_XrY := by dsimp [g_XrY]; split_ifs with h; norm_num; exact (hVc.resolve_left h).1
 have hgvp : 0 < g_Vcond := by dsimp [g_Vcond]; split_ifs with h; norm_num; exact (hVc.resolve_left h).2
 let γ : ℝ := min g_c1 (min g_E2 (min g_E7a (min g_E7b (min g_XrY g_Vcond))))
 have hgp : 0 < γ := by dsimp [γ]; exact lt_min hgc1p (lt_min hge2p (lt_min hg7ap (lt_min hg7bp (lt_min hgxp hgvp))))
 have hgc1 : γ ≤ g_c1 := min_le_left _ _
 have hge2 : γ ≤ g_E2 := le_trans (min_le_right _ _) (min_le_left _ _)
 have hg7a : γ ≤ g_E7a := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
 have hg7b : γ ≤ g_E7b := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
 have hgx : γ ≤ g_XrY := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
 let m3 := |cE P2 KV'| + |cE P2 KYr3| + |cE P2 KVYr|
 let m2 := |cE Pc K_U| + |cE Pc KYr2| + |cE Pc KUYr|
 let m5 := |cE Pe K_Xr| + |cE Pe KY5| + |cE Pe KXrY|
 let m6 := |cE pQ Kc1| + |cE pQ K_Y1| + |cE pQ K_J1|
 let m7s := |cE P2 K_X| + |cE P2 K_VY| + |cE P2 KXVY|
 let m7d := |cE P2 Kc2| + |cE P2 KY2| + |cE P2 KJ2|
 let m7b := |cE Pd Kc3| + |cE Pd K_Y3| + |cE Pd K_J3|
 have hm3 : 0 ≤ m3 := by positivity
 have hm2 : 0 ≤ m2 := by positivity
 have hm5 : 0 ≤ m5 := by positivity
 have hm6 : 0 ≤ m6 := by positivity
 have hm7s : 0 ≤ m7s := by positivity
 have hm7d : 0 ≤ m7d := by positivity
 have hm7b : 0 ≤ m7b := by positivity
 let Me : ℝ := 1 + m3 + m2 + m5 + m6 + m7s + m7d + m7b
 have hMep : 0 < Me := by dsimp [Me]; linarith
 let δ₀ : ℝ := min (1 / 100) (γ / (300 * Me))
 have hd0p : 0 < δ₀ := lt_min (by norm_num) (div_pos hgp (by positivity))
 have hd0l1 : δ₀ ≤ 1 / 100 := min_le_left _ _
 have hd0l2 : δ₀ ≤ γ / (300 * Me) := min_le_right _ _
 let δ₁ : ℝ := δ₀ + δ₀ + δ₀ * δ₀
 let δ₂ : ℝ := δ₁ + δ₁ + δ₁ * δ₁
 let δ₃ : ℝ := δ₂ + δ₂ + δ₂ * δ₂
 have hsp : ∀ {x : ℝ}, 0 < x → 0 < x + x + x * x := fun hx => by nlinarith
 have hsl : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → x ≤ y → x + x + x * x ≤ 3 * y := fun hx hx1 hxy => by nlinarith
 have hsg : ∀ {x : ℝ}, 0 ≤ x → x ≤ x + x + x * x := fun hx => by nlinarith
 have hd1p : 0 < δ₁ := hsp hd0p
 have hd2p : 0 < δ₂ := hsp hd1p
 have hd1le : δ₁ ≤ 3 * δ₀ := hsl hd0p.le (by linarith) le_rfl
 have hd2le : δ₂ ≤ 9 * δ₀ := by have := hsl hd1p.le (by linarith) hd1le; linarith
 have hd3le : δ₃ ≤ 27 * δ₀ := by have := hsl hd2p.le (by linarith) hd2le; linarith
 have hd3l : δ₃ < 1 / 2 := by linarith
 have hd01 : δ₀ ≤ δ₁ := hsg hd0p.le
 have hd12 : δ₁ ≤ δ₂ := hsg hd1p.le
 have hd23 : δ₂ ≤ δ₃ := hsg hd2p.le

 have hd3nn : 0 ≤ δ₃ := le_trans hd0p.le (le_trans hd01 (le_trans hd12 hd23))
 have hd3M : δ₃ * Me < γ / 8 := by
   have h1 : δ₀ * Me ≤ γ / 300 := by
     have := mr hd0l2 hMep.le
     have hsimp : γ / (300 * Me) * Me = γ / 300 := by field_simp [hMep.ne']
     linarith
   have h2 : δ₃ * Me ≤ 27 * (δ₀ * Me) := by
     have := mr hd3le hMep.le; linarith
   linarith
 have hd1M : δ₁ * Me < γ / 8 := lt_of_le_of_lt (mr (le_trans hd12 hd23) hMep.le) hd3M
 have hd2M : δ₂ * Me < γ / 8 := lt_of_le_of_lt (mr hd23 hMep.le) hd3M
 obtain ⟨C, hC_nn, hSB⟩ := sb_err hW hpQ hpW hpU hpX hpXr hpV w0 u0 x0 xr0 y0 yr0 v0
 obtain ⟨N_ts, hNtp, hTS⟩ := st_ts hpQ hd0p
 have hη10 : 0 < η / 10 := by linarith
 have hc8 : 0 < γ / 8 := by linarith
 obtain ⟨N_c0, hN_c0⟩ := exists_nat_gt (C / ((η / 10) * (1 - δ₀) * δ₀ ^ 2))
 obtain ⟨N_c1, hN_c1⟩ := exists_nat_gt (C / ((η / 10) * (1 - δ₁) * δ₁ ^ 2))
 obtain ⟨N_c2, hN_c2⟩ := exists_nat_gt (C / ((η / 10) * (1 - δ₂) * δ₂ ^ 2))
 obtain ⟨N_exp, hN_exp⟩ := en_e2r hc8 hη10
 obtain ⟨N_pow, hN_pow⟩ := en_2r (A := 4) hc8 hη10
 let N0 := max N_ts (max (max N_c0 (max N_c1 N_c2)) (max N_exp N_pow))
 refine ⟨N0, lll hNtp (le_max_left _ _), ?_⟩
 intro n hn M1 M2
 have hnp : 0 < n := lll (lll hNtp (le_max_left _ _)) hn
 have hn_ts : N_ts ≤ n := le_trans (le_max_left _ _) hn
 have hn_c0 : N_c0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
 have hn_c1 : N_c1 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
 have hn_c2 : N_c2 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
 have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
 have hn_pow : N_pow ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
 obtain ⟨q, hq⟩ := hTS n hn_ts
 have h1p : 0 < M1 := lll Nat.zero_lt_one (Nat.le_max_left _ _)
 have h2p : 0 < M2 := lll Nat.zero_lt_one (Nat.le_max_left _ _)
 have h21g : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1) := Real.one_le_rpow (by norm_num) (by positivity)
 have h22g : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R2) := Real.one_le_rpow (by norm_num) (by positivity)
 have h1l : (M1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1) := by
   have hfl : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R1)) := Nat.le_floor (by simpa using h21g)
   have hM1_eq : M1 = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R1)) := by dsimp [M1]; unfold Nat.max; omega
   rw [hM1_eq]; exact Nat.floor_le (by positivity)
 have h2l : (M2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R2) := by
   have hfl : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R2)) := Nat.le_floor (by simpa using h22g)
   have hM2_eq : M2 = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R2)) := by dsimp [M2]; unfold Nat.max; omega
   rw [hM2_eq]; exact Nat.floor_le (by positivity)
 have h1ml : ((M1 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1) := by
   have : ((M1 - 1 : ℕ) : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast Nat.sub_le M1 1
   linarith
 have h2ml : ((M2 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R2) := by
   have : ((M2 - 1 : ℕ) : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast Nat.sub_le M2 1
   linarith
 have h1e1 : R1 = 0 → M1 = 1 := fun h => by simp [M1, h]
 have h2e1 : R2 = 0 → M2 = 1 := fun h => by simp [M2, h]
 let R_hat : ℝ := IVYr + γ / 4
 let R_r : ℝ := min (IXrY - γ / 2) R_hat
 let K : ℕ := if Subsingleton V then 1 else Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R_r)))
 let S : ℕ := if Subsingleton V then 1 else Nat.max 1 (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ)))
 have hKp : 0 < K := by dsimp [K]; split_ifs; norm_num; exact lll Nat.zero_lt_one (Nat.le_max_left _ _)
 have hSp : 0 < S := by dsimp [S]; split_ifs; norm_num; exact lll Nat.zero_lt_one (Nat.le_max_left _ _)
 obtain ⟨tx, rtx, rE, dec1, dec2, hbound⟩ := hSB hnp h1p h2p hKp hSp hd0p hd3l hq
 refine ⟨K, hKp, BCB Wa U X Xr V n M1 M2 K S, inferInstance, bCBp pW pXr pU pX KV q, bCBp_P hpW hpXr hpU hpX hKV q, tx, rtx, rE, dec1, dec2, fun a0 k0 a1 a2 => ?_⟩
 refine le_trans (hbound a0 k0 a1 a2) ?_
 have hch : ∀ {δ : ℝ} {Nc : ℕ}, 0 < δ → δ < 1 → C / ((η / 10) * (1 - δ) * δ ^ 2) < (Nc : ℝ) → Nc ≤ n → C / ((n : ℝ) * (1 - δ) * δ ^ 2) ≤ η / 10 := by
   intro δ Nc hδp hδ1 hNc hle
   have hden_pos : 0 < (1 - δ) * δ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hδp)
   have hnd_pos : 0 < (n : ℝ) * (1 - δ) * δ ^ 2 := by rw [mul_assoc]; exact mul_pos (ncp.mpr hnp) hden_pos
   have hn_gt : C / ((η / 10) * (1 - δ) * δ ^ 2) < (n : ℝ) := lll hNc (by exact_mod_cast hle)
   rw [div_le_iff₀ hnd_pos]
   have h1 := (div_lt_iff₀ (by rw [mul_assoc]; exact mul_pos hη10 hden_pos)).mp hn_gt
   have heq : (n : ℝ) * ((η / 10) * (1 - δ) * δ ^ 2) = (η / 10) * ((n : ℝ) * (1 - δ) * δ ^ 2) := by ring
   linarith
 have ht1 : C / ((n : ℝ) * (1 - δ₀) * δ₀ ^ 2) ≤ η / 10 := hch hd0p (by linarith) hN_c0 hn_c0
 have ht2 : C / ((n : ℝ) * (1 - δ₁) * δ₁ ^ 2) ≤ η / 10 := hch hd1p (by linarith) hN_c1 hn_c1
 have ht3 : C / ((n : ℝ) * (1 - δ₂) * δ₂ ^ 2) ≤ η / 10 := hch hd2p (by linarith) hN_c2 hn_c2
 have hpow4 : 4 * (2 : ℝ) ^ (-(n : ℝ) * (γ / 8)) ≤ η / 10 := hN_pow n hn_pow
 have hpkb : ∀ {A r e : ℝ}, 0 ≤ A → A ≤ 4 → γ / 8 ≤ e - r → A * (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ (-(n : ℝ) * e) ≤ η / 10 := by
   intro A r e hA0 hA4 hgap
   have hcomb : (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ (-(n : ℝ) * e) = (2 : ℝ) ^ (-(n : ℝ) * (e - r)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
   rw [mul_assoc, hcomb]
   have hmono : (2 : ℝ) ^ (-(n : ℝ) * (e - r)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (γ / 8)) := rp_le (by norm_num) (by have := ml hgap (ncn (α := ℝ) n); linarith)
   calc A * (2 : ℝ) ^ (-(n : ℝ) * (e - r)) ≤ 4 * (2 : ℝ) ^ (-(n : ℝ) * (γ / 8)) := mul_le_mul hA4 hmono (rp2p _).le (by norm_num)
     _ ≤ η / 10 := hpow4
 have hpr : ∀ {δ a b d : ℝ}, 0 ≤ δ → |a| + |b| + |d| ≤ Me → (a + b - d) - δ * Me ≤ (1 - δ) * a + (1 - δ) * b - (1 + δ) * d := by
   intro δ a b d hδ hM
   have h1 : a + b + d ≤ |a| + |b| + |d| := by linarith [le_abs_self a, le_abs_self b, le_abs_self d]
   have := ml (le_trans h1 hM) hδ; linarith
 have ht5 : ((M1 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) ≤ η / 10 := by
   by_cases hR1 : R1 = 0
   · rw [h1e1 hR1]; simp; linarith
   · have hgap : γ / 8 ≤ ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr) - R1 := by
       have hM : |cE Pc K_U| + |cE Pc KYr2| + |cE Pc KUYr| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
       have hp := hpr hd1p.le hM
       have hg : γ ≤ IUYr - R1 := by simpa [g_E2, hR1] using hge2
       linarith [he2]
     calc _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * R1) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₁) * cE Pc K_U + (1 - δ₁) * cE Pc KYr2 - (1 + δ₁) * cE Pc KUYr)) := by
           rw [one_mul]; exact mr h1ml (rp2p _).le
       _ ≤ η / 10 := hpkb (by norm_num) (by norm_num) hgap
 have ht8 : ((M2 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) ≤ η / 10 := by
   by_cases hR2 : R2 = 0
   · rw [h2e1 hR2]; simp; linarith
   · have hgap : γ / 8 ≤ ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY) - R2 := by
       have hM : |cE P2 K_X| + |cE P2 K_VY| + |cE P2 KXVY| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
       have hp := hpr hd3nn hM
       have hg : γ ≤ IXVY - R2 := by simpa [g_E7a, hR2] using hg7a
       linarith [he7s]
     calc _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * R2) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 K_X + (1 - δ₃) * cE P2 K_VY - (1 + δ₃) * cE P2 KXVY)) := by
           rw [one_mul]; exact mr h2ml (rp2p _).le
       _ ≤ η / 10 := hpkb (by norm_num) (by norm_num) hgap
 have hM6 : |cE pQ Kc1| + |cE pQ K_Y1| + |cE pQ K_J1| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
 by_cases hsub : Subsingleton V
 · have hK1 : K = 1 := if_pos hsub
   have hS1 : S = 1 := if_pos hsub
   have ht4 : (if Subsingleton V then (0 : ℝ) else Real.exp (-((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)))) ≤ η / 10 := by rw [if_pos hsub]; linarith
   have ht6 : ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) ≤ η / 10 := by rw [hK1]; simp; linarith
   have ht7 : ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) * (K : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) ≤ η / 10 := by
     rw [hK1, hS1]; simp only [Nat.cast_one, mul_one]
     have hprod : ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * (R1 + R2)) := by
       rw [one_mul, show (n : ℝ) * (R1 + R2) = (n : ℝ) * R1 + (n : ℝ) * R2 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
       exact mul_le_mul h1ml h2l (ncn _) (rp2p _).le
     have hgap : γ / 8 ≤ ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1) - (R1 + R2) := by
       have hp := hpr hd3nn hM6
       linarith [he6, hgc1, hIVn]
     exact le_trans (mr hprod (rp2p _).le) (hpkb (by norm_num) (by norm_num) hgap)
   have ht9 : ((M2 - 1 : ℕ) : ℝ) * (if S = 1 then (0 : ℝ) else (S : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) ≤ η / 10 := by rw [hS1]; simp; linarith
   have ht10 : ((M2 - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) ≤ η / 10 := by rw [hK1]; simp; linarith
   linarith
 · have hXg : γ ≤ IXrY := by simpa [g_XrY, hsub] using hgx
   have hRrp : 0 < R_r := lt_min (by linarith) (by dsimp [R_hat]; linarith)
   have hRrlh : R_r ≤ R_hat := min_le_right _ _
   have hRrlx : R_r ≤ IXrY - γ / 2 := min_le_left _ _
   have h2rg : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_r) := Real.one_le_rpow (by norm_num) (by positivity)
   have hKe : K = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R_r)) := by
     have hfl : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R_r)) := Nat.le_floor (by simpa using h2rg)
     dsimp [K]; rw [if_neg hsub]; unfold Nat.max; omega
   have hKl : (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_r) := by rw [hKe]; exact Nat.floor_le (by positivity)
   have hKg : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R_r) ≤ (K : ℝ) := by
     have hlt : (2 : ℝ) ^ ((n : ℝ) * R_r) < (K : ℝ) + 1 := by rw [hKe]; exact Nat.lt_floor_add_one _
     have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKp
     linarith
   have hrg : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ) := by
     rw [le_div_iff₀ (ncp.mpr hKp), one_mul]
     exact le_trans hKl (rp_le (by norm_num) (ml hRrlh (ncn n)))
   have hSe : S = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ)) := by
     have hcl : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ)) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
     dsimp [S]; rw [if_neg hsub]; unfold Nat.max; omega
   have hKSg : (2 : ℝ) ^ ((n : ℝ) * R_hat) ≤ ((K * S : ℕ) : ℝ) := by
     rw [Nat.cast_mul, hSe]
     have h1 : (2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ)) : ℝ) := Nat.le_ceil _
     have := ml h1 (ncn (α := ℝ) K)
     rwa [mul_div_cancel₀ _ (ncp.mpr hKp).ne'] at this
   have hKSl : (K : ℝ) * (S : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R_hat) := by
     have hS_lt : (S : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ) + 1 := by rw [hSe]; exact Nat.ceil_lt_add_one (by linarith)
     have h1 := ml hS_lt.le (ncn (α := ℝ) K)
     rw [mul_add, mul_div_cancel₀ _ (ncp.mpr hKp).ne', mul_one] at h1
     have h2 : (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_hat) := le_trans hKl (rp_le (by norm_num) (ml hRrlh (ncn n)))
     linarith
   have hSl : (S : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) := by
     have hS_lt : (S : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ) + 1 := by rw [hSe]; exact Nat.ceil_lt_add_one (by linarith)
     have hdiv : (2 : ℝ) ^ ((n : ℝ) * R_hat) / (K : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) := by
       rw [div_le_iff₀ (ncp.mpr hKp)]
       have hmul : 2 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R_r)) = (2 : ℝ) ^ ((n : ℝ) * R_hat) := by
         have : 2 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R_r)) = (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) * (2 : ℝ) ^ ((n : ℝ) * R_r) := by ring
         rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
       have hge2 := ml hKg (by positivity : 0 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)))
       linarith
     have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) := Real.one_le_rpow (by norm_num) (mn (ncn _) (by linarith))
     linarith
   have ht4 : (if Subsingleton V then (0 : ℝ) else Real.exp (-((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)))) ≤ η / 10 := by
     rw [if_neg hsub]
     have hM3 : |cE P2 KV'| + |cE P2 KYr3| + |cE P2 KVYr| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
     have hE3_le : (1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr ≤ IVYr + δ₂ * Me := by
       have h1 : cE P2 KV' + cE P2 KYr3 + cE P2 KVYr ≤
           |cE P2 KV'| + |cE P2 KYr3| + |cE P2 KVYr| := by
         linarith [le_abs_self (cE P2 KV'), le_abs_self (cE P2 KYr3), le_abs_self (cE P2 KVYr)]
       have := ml (le_trans h1 hM3) hd2p.le; linarith [he3]
     have hgap : γ / 8 ≤ R_hat - ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr) := by dsimp [R_hat]; linarith
     have hexp_le : -((K * S : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)) ≤ -(1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (γ / 8)) := by
       have h1 : (2 : ℝ) ^ ((n : ℝ) * (γ / 8)) ≤ ((K * S : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)) := by
         calc (2 : ℝ) ^ ((n : ℝ) * (γ / 8)) ≤ (2 : ℝ) ^ ((n : ℝ) * (R_hat - ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr))) := rp_le (by norm_num) (by have := ml hgap (ncn (α := ℝ) n); linarith)
           _ = (2 : ℝ) ^ ((n : ℝ) * R_hat) * (2 : ℝ) ^ (-(n : ℝ) * ((1 + δ₂) * cE P2 KV' + (1 + δ₂) * cE P2 KYr3 - (1 - δ₂) * cE P2 KVYr)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
           _ ≤ _ := mr hKSg (rp2p _).le
       linarith
     exact (Real.exp_le_exp.mpr hexp_le).trans (hN_exp n hn_exp)
   have ht6 : ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY)) ≤ η / 10 := by
     have hM5 : |cE Pe K_Xr| + |cE Pe KY5| + |cE Pe KXrY| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
     have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * R_r) := by rw [one_mul]; exact le_trans (by exact_mod_cast Nat.sub_le K 1) hKl
     have hgap : γ / 8 ≤ ((1 - δ₃) * cE Pe K_Xr + (1 - δ₃) * cE Pe KY5 - (1 + δ₃) * cE Pe KXrY) - R_r := by
       have hp := hpr hd3nn hM5
       linarith [he5]
     exact le_trans (mr hKm1 (rp2p _).le) (hpkb (by norm_num) (by norm_num) hgap)
   have ht7 : ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) * (K : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1)) ≤ η / 10 := by
     have hprod : ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) * (K : ℝ) * (S : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (R1 + R2 + R_hat)) := by
       have h1 : ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R1 + R2)) := by
         rw [show (n : ℝ) * (R1 + R2) = (n : ℝ) * R1 + (n : ℝ) * R2 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
         exact mul_le_mul h1ml h2l (ncn _) (rp2p _).le
       have h2 : ((M1 - 1 : ℕ) : ℝ) * (M2 : ℝ) * ((K : ℝ) * (S : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) * (R1 + R2)) * (2 * (2 : ℝ) ^ ((n : ℝ) * R_hat)) := mul_le_mul h1 hKSl (by positivity) (rp2p _).le
       have h3 : (2 : ℝ) ^ ((n : ℝ) * (R1 + R2)) * (2 * (2 : ℝ) ^ ((n : ℝ) * R_hat)) = 2 * (2 : ℝ) ^ ((n : ℝ) * (R1 + R2 + R_hat)) := by
         have : (2 : ℝ) ^ ((n : ℝ) * (R1 + R2)) * (2 * (2 : ℝ) ^ ((n : ℝ) * R_hat)) = 2 * ((2 : ℝ) ^ ((n : ℝ) * (R1 + R2)) * (2 : ℝ) ^ ((n : ℝ) * R_hat)) := by ring
         rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
       linarith
     have hgap : γ / 8 ≤ ((1 - δ₃) * cE pQ Kc1 + (1 - δ₃) * cE pQ K_Y1 - (1 + δ₃) * cE pQ K_J1) - (R1 + R2 + R_hat) := by
       have hp := hpr hd3nn hM6
       dsimp [R_hat]; linarith [he6, hgc1]
     exact le_trans (mr hprod (rp2p _).le) (hpkb (by norm_num) (by norm_num) hgap)
   have ht9 : ((M2 - 1 : ℕ) : ℝ) * (if S = 1 then (0 : ℝ) else (S : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2)) ≤ η / 10 := by
     by_cases hR2 : R2 = 0
     · rw [h2e1 hR2]; simp; linarith
     · have hM7d : |cE P2 Kc2| + |cE P2 KY2| + |cE P2 KJ2| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
       have hSif_le : (if S = 1 then (0 : ℝ) else (S : ℝ)) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r)) := by split_ifs; positivity; exact hSl
       have hprod : ((M2 - 1 : ℕ) : ℝ) * (if S = 1 then (0 : ℝ) else (S : ℝ)) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R2 + (R_hat - R_r))) := by
         have h1 := mul_le_mul h2ml hSif_le (by split_ifs <;> positivity) (rp2p _).le
         have h2 : (2 : ℝ) ^ ((n : ℝ) * R2) * (4 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r))) = 4 * (2 : ℝ) ^ ((n : ℝ) * (R2 + (R_hat - R_r))) := by
           have : (2 : ℝ) ^ ((n : ℝ) * R2) * (4 * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r))) = 4 * ((2 : ℝ) ^ ((n : ℝ) * R2) * (2 : ℝ) ^ ((n : ℝ) * (R_hat - R_r))) := by ring
           rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
         linarith
       have hgap : γ / 8 ≤ ((1 - δ₃) * cE P2 Kc2 + (1 - δ₃) * cE P2 KY2 - (1 + δ₃) * cE P2 KJ2) - (R2 + (R_hat - R_r)) := by
         have hp := hpr hd3nn hM7d
         have hg1 : γ ≤ IXVY - R2 := by simpa [g_E7a, hR2] using hg7a
         have hg2 : γ ≤ (IXVY + IXrY - IYVc) - R2 := by simpa [g_E7b, hR2] using hg7b
         by_cases hmin : R_hat ≤ IXrY - γ / 2
         · have hRr_eq : R_r = R_hat := min_eq_right hmin
           rw [hRr_eq]; linarith [he7d, hIVg]
         · have hRr_eq : R_r = IXrY - γ / 2 := min_eq_left (le_of_not_ge hmin)
           rw [hRr_eq]; dsimp [R_hat]; linarith [he7d]
       exact le_trans (mr hprod (rp2p _).le) (hpkb (by norm_num) (by norm_num) hgap)
   have ht10 : ((M2 - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3)) ≤ η / 10 := by
     by_cases hR2 : R2 = 0
     · rw [h2e1 hR2]; simp; linarith
     · have hM7b : |cE Pd Kc3| + |cE Pd K_Y3| + |cE Pd K_J3| ≤ Me := by dsimp [Me, m3, m2, m5, m6, m7s, m7d, m7b]; linarith
       have hprod : ((M2 - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * (S : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (R2 + R_hat)) := by
         have hKm1S : ((K - 1 : ℕ) : ℝ) * (S : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R_hat) := le_trans (mr (by exact_mod_cast Nat.sub_le K 1) (ncn _)) hKSl
         have h1 : ((M2 - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) * (S : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) * R2) * (2 * (2 : ℝ) ^ ((n : ℝ) * R_hat)) := mul_le_mul h2ml hKm1S (by positivity) (rp2p _).le
         have h2 : (2 : ℝ) ^ ((n : ℝ) * R2) * (2 * (2 : ℝ) ^ ((n : ℝ) * R_hat)) = 2 * (2 : ℝ) ^ ((n : ℝ) * (R2 + R_hat)) := by
           have : (2 : ℝ) ^ ((n : ℝ) * R2) * (2 * (2 : ℝ) ^ ((n : ℝ) * R_hat)) = 2 * ((2 : ℝ) ^ ((n : ℝ) * R2) * (2 : ℝ) ^ ((n : ℝ) * R_hat)) := by ring
           rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
         linarith
       have hgap : γ / 8 ≤ ((1 - δ₃) * cE Pd Kc3 + (1 - δ₃) * cE Pd K_Y3 - (1 + δ₃) * cE Pd K_J3) - (R2 + R_hat) := by
         have hp := hpr hd3nn hM7b
         have hg2 : γ ≤ (IXVY + IXrY - IYVc) - R2 := by simpa [g_E7b, hR2] using hg7b
         dsimp [R_hat]; linarith [he7b]
       exact le_trans (mr hprod (rp2p _).le) (hpkb (by norm_num) (by norm_num) hgap)
   linarith
lemma t7_aa {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) (hVc : Subsingleton V ∨ (0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) ∧ 0 < cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) + cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)) - cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) (thm7Joint W pQ pW pU pX pXr pV)))) {R : ℝ} (hRn : 0 ≤ R) (hRl : R < thm7MinRate (thm7Joint W pQ pW pU pX pXr pV)) : IsRelayAchievable W R := by
 haveI : Nonempty Q := iP_ne hpQ
 haveI : Nonempty Wa := iK_ne hpW
 haveI : Nonempty U := iK_ne hpU
 haveI : Nonempty X := iK_ne hpX
 haveI : Nonempty Xr := iK_ne hpXr
 let J := thm7Joint W pQ pW pU pX pXr pV
 let IUYr := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) J)
 let IXrY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) J)
 let IXXY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) J)
 let IYVf := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
 let IXVY := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) J)
 let IYVc := cmi (push (fun t : T8 Q Wa U X Xr Y Yr V => (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) J)
 let Δ : ℝ := thm7MinRate J - R
 have hΔ : 0 < Δ := sub_pos.mpr hRl
 let R' : ℝ := R + Δ / 2
 let γ_s : ℝ := Δ / 4
 have hR'_gt : R < R' := by dsimp [R']; linarith
 have hR'_pos : 0 < R' := by linarith
 have hthm7_eq : thm7MinRate J = min (IXXY - IYVf) (min (IXVY + IUYr) (IXVY + IUYr + IXrY - IYVc)) := rfl
 have hR'c1 : R' + γ_s < IXXY - IYVf := by dsimp [R', γ_s, Δ]; rw [hthm7_eq]; linarith [min_le_left (IXXY - IYVf) (min (IXVY + IUYr) (IXVY + IUYr + IXrY - IYVc))]
 have hR'c2 : R' + γ_s < IXVY + IUYr := by dsimp [R', γ_s, Δ]; rw [hthm7_eq]; linarith [le_trans (min_le_right (IXXY - IYVf) _) (min_le_left (IXVY + IUYr) (IXVY + IUYr + IXrY - IYVc))]
 have hR'c3 : R' + γ_s < IXVY + IUYr + IXrY - IYVc := by dsimp [R', γ_s, Δ]; rw [hthm7_eq]; linarith [le_trans (min_le_right (IXXY - IYVf) _) (min_le_right (IXVY + IUYr) (IXVY + IUYr + IXrY - IYVc))]
 let R1 : ℝ := if IUYr ≤ γ_s then 0 else min (IUYr - γ_s) R'
 let R2 : ℝ := R' - R1
 have h1n : 0 ≤ R1 := by dsimp [R1]; split_ifs with h; exact le_refl 0; exact le_min (by linarith) hR'_pos.le
 have h2n : 0 ≤ R2 := by dsimp [R2, R1]; split_ifs with h; linarith; linarith [min_le_right (IUYr - γ_s) R']
 have hRsum : R1 + R2 = R' := by dsimp [R2]; ring
 have hR1l : R1 = 0 ∨ R1 < IUYr := by
   dsimp [R1]; split_ifs with h
   · exact Or.inl rfl
   · right; linarith [min_le_left (IUYr - γ_s) R', show 0 < γ_s by dsimp [γ_s]; linarith]
 have hRsl : R1 + R2 < IXXY - IYVf := by rw [hRsum]; linarith [show 0 < γ_s by dsimp [γ_s]; linarith]
 have hR2l1 : R2 = 0 ∨ R2 < IXVY := by
   dsimp [R2, R1]; split_ifs with h
   · right; linarith
   · by_cases hle : R' ≤ IUYr - γ_s
     · left; rw [min_eq_right hle]; ring
     · right; rw [min_eq_left (le_of_not_ge hle)]; linarith
 have hR2l2 : R2 = 0 ∨ R2 < IXVY + IXrY - IYVc := by
   dsimp [R2, R1]; split_ifs with h
   · right; linarith
   · by_cases hle : R' ≤ IUYr - γ_s
     · left; rw [min_eq_right hle]; ring
     · right; rw [min_eq_left (le_of_not_ge hle)]; linarith
 refine ⟨hRn, fun ε hε => ?_⟩
 obtain ⟨B0, hB0⟩ := exists_nat_gt (2 * R / (R' - R) + 1)
 let B : ℕ := max 2 B0
 have hB2 : 2 ≤ B := le_max_left _ _
 have hB_rate : ((B + 1 : ℕ) : ℝ) * R < ((B - 1 : ℕ) : ℝ) * R' := by
   have hB_gt : 2 * R / (R' - R) + 1 < (B : ℝ) := lll hB0 (by exact_mod_cast le_max_right 2 B0)
   have hdiff : 0 < R' - R := sub_pos.mpr hR'_gt
   have h1 : 2 * R < ((B : ℝ) - 1) * (R' - R) := (div_lt_iff₀ hdiff).mp (by linarith)
   have hBm1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
   have hBp1 : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := by push_cast; ring
   rw [hBm1, hBp1]; nlinarith
 let η : ℝ := ε / ((B + 1 : ℕ) : ℝ)
 have hη : 0 < η := div_pos hε (by positivity)
 obtain ⟨N0, hN0p, hSB⟩ := sb_rc hW hpQ hpW hpU hpX hpXr hpV h1n h2n hη hVc hR1l hRsl hR2l1 hR2l2
 let gap_B : ℝ := ((B - 1 : ℕ) : ℝ) * R' - ((B + 1 : ℕ) : ℝ) * R
 have hgap_B : 0 < gap_B := sub_pos.mpr hB_rate
 obtain ⟨n1, hn1⟩ := exists_nat_gt ((((B + 1 : ℕ) : ℝ) * R + 2 * ((B - 1 : ℕ) : ℝ)) / gap_B)
 let n_min := max N0 n1
 refine ⟨(B + 1) * n_min, fun N hN => ?_⟩
 generalize hn_def : N / (B + 1) = n
 generalize hrem_def : N % (B + 1) = rem
 have hN_eq : (B + 1) * n + rem = N := by rw [← hn_def, ← hrem_def]; exact Nat.div_add_mod N (B + 1)
 have hn_ge_min : n_min ≤ n := by rw [← hn_def]; exact (Nat.le_div_iff_mul_le (by omega : 0 < B + 1)).mpr (by linarith)
 have hn_ge0 : N0 ≤ n := le_trans (le_max_left _ _) hn_ge_min
 have hn_ge1 : n1 ≤ n := le_trans (le_max_right _ _) hn_ge_min
 have hnp : 0 < n := lll hN0p hn_ge0
 have hrem_lt : rem < B + 1 := by rw [← hrem_def]; exact Nat.mod_lt N (by omega)
 let M1 := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R1)))
 let M2 := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R2)))
 have h1p : 0 < M1 := lll Nat.zero_lt_one (Nat.le_max_left _ _)
 have h2p : 0 < M2 := lll Nat.zero_lt_one (Nat.le_max_left _ _)
 let Mr := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R)))
 have hMrp : 0 < Mr := lll Nat.zero_lt_one (Nat.le_max_left _ _)
 have hMrl : Mr ≤ (M1 * M2) ^ (B - 1) := by
   have hM1_ge : (2 : ℝ) ^ ((n : ℝ) * R1 - 1) ≤ (M1 : ℝ) := by
     have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1) := Real.one_le_rpow (by norm_num) (by positivity)
     have hM1_eq : M1 = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R1)) := Nat.max_eq_right (Nat.le_floor (by simpa using h2ge1))
     have hlt : (2 : ℝ) ^ ((n : ℝ) * R1) < (M1 : ℝ) + 1 := by rw [hM1_eq]; exact Nat.lt_floor_add_one _
     have hM1_1 : (1 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast h1p
     have hsub : (2 : ℝ) ^ ((n : ℝ) * R1 - 1) = (2 : ℝ) ^ ((n : ℝ) * R1) / 2 := by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
     linarith
   have hM2_ge : (2 : ℝ) ^ ((n : ℝ) * R2 - 1) ≤ (M2 : ℝ) := by
     have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R2) := Real.one_le_rpow (by norm_num) (by positivity)
     have hM2_eq : M2 = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R2)) := Nat.max_eq_right (Nat.le_floor (by simpa using h2ge1))
     have hlt : (2 : ℝ) ^ ((n : ℝ) * R2) < (M2 : ℝ) + 1 := by rw [hM2_eq]; exact Nat.lt_floor_add_one _
     have hM2_1 : (1 : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast h2p
     have hsub : (2 : ℝ) ^ ((n : ℝ) * R2 - 1) = (2 : ℝ) ^ ((n : ℝ) * R2) / 2 := by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
     linarith
   have hM12_ge : (2 : ℝ) ^ ((n : ℝ) * R' - 2) ≤ ((M1 * M2 : ℕ) : ℝ) := by
     rw [Nat.cast_mul]
     calc (2 : ℝ) ^ ((n : ℝ) * R' - 2) = (2 : ℝ) ^ ((n : ℝ) * R1 - 1) * (2 : ℝ) ^ ((n : ℝ) * R2 - 1) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; rw [← hRsum]; ring
       _ ≤ (M1 : ℝ) * (M2 : ℝ) := mul_le_mul hM1_ge hM2_ge (rp2p _).le (ncn _)
   have hpow_ge : (2 : ℝ) ^ (((B - 1 : ℕ) : ℝ) * ((n : ℝ) * R' - 2)) ≤ (((M1 * M2) ^ (B - 1) : ℕ) : ℝ) := by
     rw [Nat.cast_pow, show (2 : ℝ) ^ (((B - 1 : ℕ) : ℝ) * ((n : ℝ) * R' - 2)) = ((2 : ℝ) ^ ((n : ℝ) * R' - 2)) ^ (B - 1) by
       rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring]
     exact pow_le_pow_left₀ (rp2p _).le hM12_ge _
   have hexp_le : (N : ℝ) * R ≤ ((B - 1 : ℕ) : ℝ) * ((n : ℝ) * R' - 2) := by
     have hN_r : (N : ℝ) = ((B + 1 : ℕ) : ℝ) * (n : ℝ) + (rem : ℝ) := by exact_mod_cast hN_eq.symm
     have hrem_r : (rem : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hrem_lt.le
     have hn_gt : (((B + 1 : ℕ) : ℝ) * R + 2 * ((B - 1 : ℕ) : ℝ)) / gap_B < (n : ℝ) := lll hn1 (by exact_mod_cast hn_ge1)
     have h1 := (div_lt_iff₀ hgap_B).mp hn_gt
     rw [hN_r]; dsimp [gap_B] at h1; nlinarith
   have h2NR_le : (2 : ℝ) ^ ((N : ℝ) * R) ≤ (((M1 * M2) ^ (B - 1) : ℕ) : ℝ) := le_trans (rp_le (by norm_num) hexp_le) hpow_ge
   dsimp [Mr]
   exact Nat.max_le.mpr ⟨Nat.one_le_pow _ _ (Nat.mul_pos h1p h2p), Nat.floor_le_of_le h2NR_le⟩
 obtain ⟨K, hKp, CB, _, cP, hcP, tx, rtx, rE, dec1, dec2, hbl⟩ := hSB n hn_ge0
 obtain ⟨enc, relay, dec, herr⟩ := bm_le (rem := rem) hW hB2 hnp h1p h2p hKp hMrp hMrl hcP tx rtx rE dec1 dec2 hbl
 have hε_eq : ((B + 1 : ℕ) : ℝ) * η = ε := mul_div_cancel₀ ε (by positivity)
 rw [hε_eq] at herr
 clear hn_def hrem_def hN
 subst hN_eq
 exact ⟨enc, relay, dec, herr⟩
lemma t7_a {X Xr Y Yr Q Wa U V : Type} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr] [Fintype Q] [Fintype Wa] [Fintype U] [Fintype V] {W : X × Xr → Y × Yr → ℝ} (hW : iK W) {pQ : Q → ℝ} (hpQ : iP pQ) {pW : Q → Wa → ℝ} (hpW : iK pW) {pU : Wa × Q → U → ℝ} (hpU : iK pU) {pX : U × Q → X → ℝ} (hpX : iK pX) {pXr : Wa × Q → Xr → ℝ} (hpXr : iK pXr) {pV : U × Xr × Yr × Q → V → ℝ} (hpV : iK pV) {R : ℝ} (hRn : 0 ≤ R) (hRl : R < thm7MinRate (thm7Joint W pQ pW pU pX pXr pV)) : IsRelayAchievable W R := by
 rcases t7_Vred hW hpQ hpW hpU hpX hpXr hpV with hpos | hle
 · exact t7_aa hW hpQ hpW hpU hpX hpXr hpV (Or.inr hpos) hRn hRl
 · have hpV0 : iK (fun (_ : U × Xr × Yr × Q) (_ : Fin 1) => (1 : ℝ)) := ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
   exact t7_aa hW hpQ hpW hpU hpX hpXr hpV0 (Or.inl inferInstance) hRn (lll hRl hle)
end OMA_itp_relay_channel_H2
theorem OMA.solution : OMA.R_itp_relay_channel_R1.H2 := by
 intro kX kXr kY kYr W hW
 unfold coverElGamalTheorem7Rate relayCapacity
 set S_thm7 := { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : Fin kQ → ℝ) (pW : Fin kQ → Fin kW → ℝ) (pU : Fin kW × Fin kQ → Fin kU → ℝ) (pX : Fin kU × Fin kQ → Fin kX → ℝ) (pXr : Fin kW × Fin kQ → Fin kXr → ℝ) (pV : Fin kU × Fin kXr × Fin kYr × Fin kQ → Fin kV → ℝ), IsPmf pQ ∧ IsKernel pW ∧ IsKernel pU ∧ IsKernel pX ∧ IsKernel pXr ∧ IsKernel pV ∧ r = thm7MinRate (thm7Joint W pQ pW pU pX pXr pV) }
 by_cases hne : S_thm7.Nonempty
 · refine csSup_le hne ?_
   rintro r ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, hpQ, hpW, hpU, hpX, hpXr, hpV, rfl⟩
   have : Nonempty (Fin kQ) := OMA_itp_relay_channel_H2.iP_ne hpQ
   have : Nonempty (Fin kW) := OMA_itp_relay_channel_H2.iK_ne hpW
   have : Nonempty (Fin kU) := OMA_itp_relay_channel_H2.iK_ne hpU
   have : Nonempty (Fin kX) := OMA_itp_relay_channel_H2.iK_ne hpX
   have : Nonempty (Fin kXr) := OMA_itp_relay_channel_H2.iK_ne hpXr
   have hach0 : IsRelayAchievable W 0 := OMA_itp_relay_channel_H2.ira0 W
   have hbdd : BddAbove { R : ℝ | IsRelayAchievable W R } := OMA_itp_relay_channel_H2.rc_bdd hW
   by_cases hr : thm7MinRate (thm7Joint W pQ pW pU pX pXr pV) ≤ 0
   · exact le_trans hr (le_csSup hbdd hach0)
   · push Not at hr
     by_contra hlt; push Not at hlt
     let R := max 0 ((sSup { R : ℝ | IsRelayAchievable W R } + thm7MinRate (thm7Joint W pQ pW pU pX pXr pV)) / 2)
     have hRl : R < thm7MinRate (thm7Joint W pQ pW pU pX pXr pV) := max_lt hr (by linarith)
     have hR_gt : sSup { R : ℝ | IsRelayAchievable W R } < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
     have hR_le : R ≤ sSup { R : ℝ | IsRelayAchievable W R } := le_csSup hbdd (OMA_itp_relay_channel_H2.t7_a hW hpQ hpW hpU hpX hpXr hpV (le_max_left _ _) hRl)
     linarith
 · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
   by_cases hpos : 0 < kX ∧ 0 < kXr
   · have : Nonempty (Fin kX) := ⟨⟨0, hpos.1⟩⟩
     have : Nonempty (Fin kXr) := ⟨⟨0, hpos.2⟩⟩
     exact le_csSup (OMA_itp_relay_channel_H2.rc_bdd hW) (OMA_itp_relay_channel_H2.ira0 W)
   · have hempty : { R : ℝ | IsRelayAchievable W R } = ∅ := by
       ext R; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
       rintro ⟨_, hach⟩
       obtain ⟨N, hN⟩ := hach 1 zero_lt_one
       obtain ⟨enc, relay, _, _⟩ := hN (max N 1) (le_max_left _ _)
       have hM : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R))) := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
       have hn1 : 0 < max N 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
       have hx : Fin kX := enc ⟨0, hM⟩ ⟨0, hn1⟩
       have hxr : Fin kXr := relay ⟨0, hn1⟩ (fun i => Fin.elim0 i)
       exact hpos ⟨Nat.pos_of_ne_zero (Fin.pos hx).ne', Nat.pos_of_ne_zero (Fin.pos hxr).ne'⟩
     rw [hempty, Real.sSup_empty]
