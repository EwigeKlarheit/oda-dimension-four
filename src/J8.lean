import J7

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def foreignRow (S : Smooth V I) (z : L4) (p : L4 →+ ℤ) :=
  ∀ i, S.D z i = 3 → p ≠ S.row i

namespace Trace

theorem one (A : S.Trace z p a u 1) (hd : ∀ i, 3 ≤ S.D z i) : 3 ≤ neg (S.D z) a := by
  have he := (balance (S.D z) a).trans A.cost
  rcases Tariff.neg_cases (a:=a) hd with h|⟨i,_,h⟩
  · rcases Tariff.pos_cases (a:=a) hd with h'|⟨j,_,h'⟩
    · omega
    have := hd j;omega
  exact (hd i).trans h

theorem three (A : S.Trace z p a u 3) (hd : ∀ i, 3 ≤ S.D z i) (hp : S.foreignRow z p) :
    3 ≤ neg (S.D z) a := by
  classical
  have he := (balance (S.D z) a).trans A.cost
  rcases Tariff.neg_cases (a:=a) hd with ⟨hn,h⟩|⟨i,_,h⟩
  · rcases Tariff.pos_cases (a:=a) hd with h'|⟨j,hj,h'⟩
    · omega
    obtain ⟨h₁,h₂,h₃⟩ := Tariff.small hd hj (by omega)
    apply False.elim;apply hp j (by omega)
    obtain ⟨v,hv,_⟩ := A.vertex
    apply AddMonoidHom.ext;intro x
    rw [S.speed_real v p x,←hv,Finset.sum_eq_single j]
    · rw [h₁,one_mul]
    · intro i _ hi;rw [le_antisymm (h₃ _ hi) (hn i),zero_mul]
    simp
  exact (hd i).trans h

theorem release (A : S.Trace z p a u 1) (B : S.Trace z p b v 3)
    (hu : ∀ i, 0 ≤ u i) (hx : 0 < x) (he : ∀ i, v i = u i + x*(a i:ℝ))
    {i : I} (hi : a i < 0) (hs : ∀ j, j ≠ i → 0 ≤ a j) : a i = -1 := by
  classical
  obtain ⟨q,hq,hot⟩ := B.vertex
  have hm : ∀ j, S.level j q ≠ 0 → b j = 0 ∧ a j ≤ 0 := by
    intro j h
    have h₀ := mt (S.level_zero j q).mpr h
    refine ⟨by simp [hq,speed,step,h₀],?_⟩
    by_contra! ht
    have h₁ : 0 < x*(a j:ℝ) := mul_pos hx (by exact_mod_cast ht)
    linarith [hot j h,he j,hu j]
  have hue := (A.relations B (by norm_num)).1 q
  change ∑ j, (b j-a j) * S.level j q = 1 at hue
  rw [Finset.sum_eq_single i] at hue
  · have h₀ : S.level i q ≠ 0 := by intro h;rw [h,mul_zero] at hue;omega
    rw [(hm _ h₀).1,zero_sub] at hue
    have h₁ : 1 ≤ S.level i q := by have := S.level_nonneg i q;omega
    have := le_mul_of_one_le_right (a := -a i) (by omega) h₁;omega
  · intro j _ hj
    by_cases ht : S.level j q = 0
    · rw [ht,mul_zero]
    obtain ⟨h₁,h₂⟩ := hm j ht
    rw [h₁,le_antisymm h₂ (hs j hj),sub_self,zero_mul]
  simp
end Trace

end Oda.Concrete.Smooth

