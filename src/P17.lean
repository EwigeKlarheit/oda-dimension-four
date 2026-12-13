import P16

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α}

namespace Team
variable (A : S.Team z i B N T X) (R : S.Outside z i)
include A R

/-- For any chosen row the opposite body has a site satisfying all
other tests. Unlike a designated contact, this site need not be on the row. -/
theorem opposite_fit (ha : a≠b) (hc : B b=B a) :
    ∃ x, S.LowSite z i (!B a) x ∧ S.Fit i N T a x := by
  obtain ⟨d,hi,hb,hz⟩ := A.blade R ha hc
  have hd : d≠0 := by intro h;rw [h,map_zero] at hb;exact zero_ne_one hb
  obtain ⟨x,hx,u,hu,hp⟩ := R.passage (B a) hd hi
  refine ⟨x,hx,hx.shelf,?_⟩
  intro l hl
  by_cases h : B l=B a
  · have hh : 0 ≤ extend (N l) d := by
      by_cases e : l=b
      · rw [e,hb];exact zero_le_one
      exact (hz _ h hl e).ge
    have hg := A.valid l _ (h.symm ▸ hp)
    rw [map_add,extend_at,map_smul,smul_eq_mul] at hg
    exact Int.cast_lt.mp ((le_add_of_nonneg_right (mul_nonneg hu hh)).trans_lt hg)
  have h' : B l=(!B a) := by cases e:B a <;> cases e':B l <;> simp_all
  exact (A.valid l).site (h'.symm ▸ hx)

theorem fit_low (D : Double X H t) (ha : H (X a)=t)
    (hx : S.Fit i N T a x) : H x≤t := by
  by_contra! high
  obtain ⟨P⟩ := A.pane (A.card R) D
  obtain ⟨Q⟩ := A.pane (A.card R) D.flip
  obtain ⟨l,hl⟩ := D.top
  obtain ⟨y,u,v,F,hy,he⟩ := A.round (A.card R) P hl (m:=H x-t) (by omega) hx.1 (by omega)
  obtain ⟨p,q,eq⟩ := A.coords (A.card R) Q D.flip hy (by rw [AddMonoidHom.neg_apply,he])
  have hm := Q.on p q
  rw [AddMonoidHom.neg_apply] at hm
  have hn : Q.atBit p q ≠ a := by intro e; rw [e] at hm; omega
  have hz := Q.excess p q (N (Q.atBit p q)) (fun _ h=>A.below h)
  rw [←eq,(A.hit _).eq] at hz
  exact hz.not_gt (F.below _ (fun c=>(A.hit c).le _) (hx.2 _ hn))

end Team

end Oda.Concrete.Smooth
