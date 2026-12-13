import J28

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i : I} {x : L4}

theorem high_criterion (h : S.sl i x = 2) {T : I → Prop} (ht : S.climb i T)
    (hx : ∀ j, S.adjacent i j → 0 ≤ S.sl j x ∧ (S.sl j x = 0 → T j)) :
    Site V 1 x := by
  apply (S.sl_iff _).mpr;intro k
  obtain ⟨v,hi,hm⟩ := S.base_top i (S.row k)
  obtain ⟨d,hd,hh,he⟩ := S.climb_chart hi ht
  rcases S.dominate _ hm (fun j hj hn => (hx _ ⟨⟨v,hi,hj⟩,hn⟩).1) (by omega) d
      (h.trans_le hh) (fun j hj hn => by
        obtain ⟨h₁,h₂⟩ := hx _ ⟨⟨v,hi,hj⟩,hn⟩
        obtain ⟨h₃,h₄⟩ := he j hn hj
        rcases h₁.eq_or_lt with h'|h'
        · rw [h₄ (h₂ h'.symm)];exact h₁
        omega) with hu|hu
  · exact sub_nonneg.mpr (hu.trans (S.on_vertex _ _))
  exact sub_nonneg.mpr (hu.trans (sub_nonneg.mp ((S.sl_iff _).mp hd k)))

theorem inner_closure (hd : ∀ j, 3 ≤ S.D z j) (h : S.sl i x = 1 ∨ S.sl i x = 2)
    (hx : ∀ j, S.adjacent i j → 1 ≤ S.sl j x) : Site V 1 x := by
  rcases h with h|h
  · exact low_criterion h (fun j hj => by have := hx j hj;omega)
  exact high_criterion h (S.reach hd _) (fun j hj => by have := hx j hj;omega)

omit [Fintype I] in
theorem distribute (T : Finset I) (a : I → ℤ) (n : ℤ)
    (ha : ∀ j ∈ T, 1 ≤ a j)
    (h : (T.card:ℤ) ≤ n) (hn : n ≤ ∑ j ∈ T, a j) :
    ∃ f : I → ℤ, (∀ j ∈ T, 1 ≤ f j ∧ f j ≤ a j) ∧ ∑ j ∈ T, f j = n := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,Finset.sum_empty] at h hn
    exact ⟨fun _ => 0, by simp, by simp;omega⟩
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one] at h
    rw [Finset.sum_insert hj] at hn
    have hh := ha j (by simp)
    have hh' : ∀ k ∈ T, 1 ≤ a k := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have hb : (T.card:ℤ) ≤ ∑ k ∈ T, a k := by
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
        (Finset.sum_le_sum (s:=T) (f:=fun _ => (1:ℤ)) hh')
    let d := max (T.card:ℤ) (n-a j)
    obtain ⟨f,hf,hf'⟩ := ih d hh' (le_max_left _ _) (max_le hb (by omega))
    refine ⟨fun k => if k=j then n-d else f k,?_,?_⟩
    · intro k hk;dsimp only
      rcases Finset.mem_insert.mp hk with rfl|ht
      · rw [if_pos rfl];unfold d;omega
      rw [if_neg (by rintro rfl;contradiction)];exact hf k ht
    rw [Finset.sum_insert hj,if_pos rfl]
    have he := Finset.sum_congr (s₁:=T) rfl (fun k hk => if_neg (by rintro rfl;contradiction) :
      ∀ k ∈ T, (if k = j then n-d else f k) = f k)
    rw [he,hf'];ring

end Oda.Concrete.Smooth

