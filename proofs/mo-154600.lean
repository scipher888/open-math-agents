import OMAStatements.S_mo_154600

namespace Z154600
open OMA.S_mo_154600

private def nxt : Fin 3 → Bool → Fin 3 | 2, _ => 2 | 0, true => 2 | 0, false => 1 | 1, _ => 0
private def aut : BuchiAutomaton Bool 3 := ⟨{0}, fun q a => {nxt q a}, {2}⟩
private def wd (m n : ℕ) : Bool := decide (n = m)
private def tgt (m n : ℕ) : Fin 3 := if m % 2 = 0 ∧ m < n then 2 else if n % 2 = 0 then 0 else 1

theorem dis : ¬ (type_of% @OMA.S_mo_154600.main) := by
  intro h
  obtain ⟨k, hk⟩ := h Bool 3
  have step (m n : ℕ) : nxt (tgt m n) (wd m n) = tgt m (n + 1) := by
    unfold tgt wd
    by_cases hA : m % 2 = 0 ∧ m < n
    · rw [if_pos hA, if_pos ⟨hA.1, by omega⟩]; rfl
    · rw [if_neg hA]
      by_cases h1 : n = m
      · subst h1
        by_cases h3 : n % 2 = 0
        · rw [if_pos h3, if_pos ⟨h3, by omega⟩]; simp [nxt]
        · rw [if_neg h3, if_neg (by omega), if_pos (by omega)]; simp [nxt]
      · rw [if_neg (show ¬ (m % 2 = 0 ∧ m < n + 1) by omega)]
        by_cases h3 : n % 2 = 0
        · rw [if_pos h3, if_neg (by omega)]; simp [h1, nxt]
        · rw [if_neg h3, if_pos (by omega)]; simp [nxt]
  have acc (m : ℕ) : Accepts aut (wd m) ↔ m % 2 = 0 := by
    refine ⟨fun ⟨ρ, hρ, hacc⟩ => ?_, fun hm => ⟨tgt m, ⟨by simp [aut, tgt], fun n => by simp [aut, step]⟩,
      fun N => ⟨N + m + 1, by omega, (by simp only [aut, tgt, Set.mem_singleton_iff]; rw [if_pos ⟨hm, by omega⟩])⟩⟩⟩
    have uniq : ∀ n, ρ n = tgt m n := fun n => by
      induction n with
      | zero => have := hρ.1; simp [aut] at this; simp [this, tgt]
      | succ n ih => have := hρ.2 n; simp only [aut, Set.mem_singleton_iff] at this; rw [this, ih, step]
    obtain ⟨n, -, hn⟩ := hacc 0
    rw [uniq n] at hn; simp only [aut, tgt, Set.mem_singleton_iff] at hn
    by_contra hm; split_ifs at hn <;> simp_all
  have hsim : SimInf k (wd k) (wd (k + 1)) :=
    ⟨fun j hj => by simp [wd, show j ≠ k by omega, show j ≠ k + 1 by omega], by
      ext w; constructor
      all_goals
        intro hw N; obtain ⟨p, hp, hpw⟩ := hw (N + k + 2)
        exact ⟨p, by omega, fun j => by rw [← hpw j]; simp [wd, show p + (j : ℕ) ≠ k by omega, show p + (j : ℕ) ≠ k + 1 by omega]⟩⟩
  have := hk (wd k) (wd (k + 1)) (fun he => by have := congrFun he k; simp [wd] at this) hsim 3 aut
    (by unfold Separates; rw [acc, acc]; omega)
  omega

end Z154600

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154600.main) := Z154600.dis
