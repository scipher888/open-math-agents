import OMAStatements.S_mo_424357
import Mathlib

namespace OMA.P_mo_424357
open OMA.S_mo_424357

private def K2 : Term := .lam (.var 2)
private def B : Term := .app K2 (.app (.var 0) (.var 0))
private def M : Term := .lam B
private def K : Term := .lam (.var 1)
private def T : Term := .app M M
private def f : ℕ → Term | 0 => T | k + 1 => .app K (f k)

theorem dis : ¬ (type_of% @OMA.S_mo_424357.main) := by
  intro h
  have sT : Step T (.app K T) := Step.beta B M
  have sKT : Step (.app K T) (.var 0) := Step.beta (.var 1) T
  have sB : Step B (.var 1) := Step.beta (.var 2) (.app (.var 0) (.var 0))
  have sf : ∀ k, Step (f k) (f (k + 1)) := fun k => by
    induction k with | zero => exact sT | succ k ih => exact Step.appR K ih
  have nvar (n : ℕ) : IsNormal (.var n) := fun _ h => by cases h
  have nK : IsNormal (.lam (.var 1)) := fun _ h => by cases h with | lam h' => cases h'
  have nK2 : IsNormal K2 := fun _ h => by cases h with | lam h' => cases h'
  have nxx : IsNormal (.app (.var 0) (.var 0)) := fun _ h => by
    cases h with | appL _ h' => cases h' | appR _ h' => cases h'
  have all_wn : ∀ s ∈ subterms T, WeaklyNormalizing s := by
    simp only [T, M, B, K2, subterms, List.forall_mem_cons, List.forall_mem_append,
      List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true]
    repeat' apply And.intro
    all_goals first
      | exact ⟨.var 0, .head sT (.single sKT), nvar 0⟩
      | exact ⟨.lam (.var 1), .single (.lam sB), nK⟩
      | exact ⟨.var 1, .single sB, nvar 1⟩
      | exact ⟨_, .refl, nK2⟩
      | exact ⟨_, .refl, nxx⟩
      | exact ⟨_, .refl, nvar _⟩
  have key : ∀ x, Acc (fun u v => Step v u) x → ∀ k, x = f k → False := fun x hx => by
    induction hx with
    | intro x _ ih => rintro k rfl; exact ih (f (k + 1)) (sf k) (k + 1) rfl
  exact key T (h T all_wn) 0 rfl

end OMA.P_mo_424357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424357.main) := OMA.P_mo_424357.dis
