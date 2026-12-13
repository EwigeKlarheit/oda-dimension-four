import M159

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

def RingChange (S:Smooth V I) (z:L4) (i:I) (c:Bool) (n:L4→+ℤ) (t:ℤ) (F:Tone) :=
  Turns (S.RingSites z i c) (asTone n) (t:ℝ) F

theorem Stack.turn [Fintype α] (L:Stack B P Q c) (A:S.Team z i B N T X)
    (R:S.Outside z i) (hp:S.Spear z i c X P.a p) (hq:S.Spear z i (!c) X Q.a q)
    (ind:p P.e*q P.f≠p P.f*q P.e):
    ∃F:Tone,S.Loud i F ∧ S.RingChange z i c n t F ∧ S.RingChange z i (!c) m s (-F)
      ∧ ∃a b l:ℝ,0<a ∧ 0<b ∧ ∀x,F x=a*p x - b*q x+l*n x:=by
  have h₁ : ∀x,Summit (S.RingSites z i c) (asTone (guide P Q p)) x →
      (t:ℝ)<asTone n x:=fun _ h=>Int.cast_lt.mpr (L.high_aim A R hp h)
  have h₂ : ∀x,Summit (S.RingSites z i (!c)) (-asTone (guide P Q p)) x →
      (t:ℝ)<asTone n x:=fun _ h=>Int.cast_lt.mpr (L.high_other A R hp h)
  have h₃ : ∀x,Summit (S.RingSites z i c) (-asTone (guide Q P q)) x →
      asTone n x≤(t:ℝ):=by
    intro x hx
    rw[asTone_at,Int.cast_le,L.low_high]
    apply L.mirror.high_other A R hq
    rwa[Bool.not_not]
  have h₄ : ∀x,Summit (S.RingSites z i (!c)) (- -asTone (guide Q P q)) x →
      asTone n x≤(t:ℝ):=by
    intro x hx
    rw[neg_neg] at hx
    rw[asTone_at,Int.cast_le,L.low_high]
    exact L.mirror.high_aim A R hq hx
  obtain ⟨u,hu,l,H,K⟩:=braid_turns (L.rises A R c) (L.rises A R (!c)) h₁ h₂ h₃ h₄
  refine ⟨_,(L.free A ind).loud hu.1.ne' l,H,?_,1-u,u,
    l+(1-u)*(p (X P.a)-p (X Q.a)-sumPos Q p)+u*(q (X Q.a)-q (X P.a)-sumPos P q),
    sub_pos.mpr hu.2,hu.1,?_⟩
  · obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩:=K
    exact ⟨⟨y,hy,Int.cast_lt.mpr ((L.low_high _).mp (Int.cast_le.mp ey))⟩,
      x,hx,Int.cast_le.mpr ((L.high_low _).mp (Int.cast_lt.mp ex))⟩
  intro x
  rw[tip_at,braid_at,AddMonoidHom.neg_apply,asTone_at,asTone_at,asTone_at,
    guide_at,guide_at,show m x= -n x by rw[L.row,AddMonoidHom.neg_apply]]
  push_cast;ring

end Oda.Concrete.Smooth

