import M166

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

variable {F G W H:Tone}

variable {a b d f l j:ℝ}

theorem Stack.sort_plate [Fintype α] (L:Stack B P Q c) (A:S.Team z i B N T X) (R:S.Outside z i)
    (H:S.Spear z i c X P.a p)
    (ha:0<a) (hb:0<b) (hd:0<d) (hf:0<f)
    (ef:∀x, F x=a*p x-b*q x+l*n x)
    (eg:∀x, G x=d*p x+f*q x+j*n x)
    (u:G P.e≤0 ∧ G P.f≤0) (v:G Q.e≤0 ∧ G Q.f≤0) (e:G (X P.a)=G (X Q.a)):
    Orders (S.plate z i c F (X P.a)) (asTone n) (t:ℝ) G:=by
  rintro x ⟨⟨hx,ex⟩,h₁⟩ y ⟨⟨hy,ey⟩,h₂⟩
  rw[asTone_at,Int.cast_lt] at h₁
  rw[asTone_at,Int.cast_le] at h₂
  have hi := L.quadrant A R hx h₁ u v e
  have ep:0<(n x:ℝ)-n (X P.a):=by rw[P.block.one];exact sub_pos.mpr (Int.cast_lt.mpr h₁)
  have eq:(n y:ℝ)-n (X P.a)≤0:=by rw[P.block.one];exact sub_nonpos.mpr (Int.cast_le.mpr h₂)
  apply lt_of_lt_of_le _ hi
  have hh:=two_rows_interpolate ep eq
    (sub_neg.mpr (Int.cast_lt.mpr (H.site _ hx)))
    (sub_neg.mpr (Int.cast_lt.mpr (H.site _ hy)))
    ha hb hd hf (q₁:=(q x:ℝ)-q (X P.a)) (q₂:=(q y:ℝ)-q (X P.a)) (u:=l) (v:=j)
    (by rw[ef,ef] at ex;linarith only [ex]) (by rw[ef,ef] at ey;linarith only [ey])
    (by rw[eg,eg] at hi;linarith only [hi])
  rw[eg,eg];linarith only [hh]

theorem Stack.no_combination [Fintype α] (L:Stack B P Q false) (A:S.Team z i B N T X)
    (R:S.Outside z i) (K:S.RingChange z i false n t F)
    (M:S.RingChange z i true m s (-F)) (h:S.Loud i F)
    (hp:S.Spear z i false X P.a p) (hq:S.Spear z i true X Q.a q)
    (ha:0<a) (hb:0<b) (hd:0<d) (hf:0<f)
    (ef:∀x, F x=a*p x-b*q x+l*n x)
    (eg:∀x, G x=d*p x+f*q x+j*n x)
    (u:G P.e≤0 ∧ G P.f≤0) (v:G Q.e≤0 ∧ G Q.f≤0) (e:G (X P.a)=G (X Q.a)):False:=by
  apply L.no_plate A R K M h (L.sort_plate A R hp ha hb hd hf ef eg u v e)
  refine L.mirror.sort_plate (q:=p) A R hq hb ha hf hd (l:=l) (j:=-j) ?_ ?_ v u e.symm
  · intro x;rw[AddMonoidHom.neg_apply,ef,L.row,AddMonoidHom.neg_apply,Int.cast_neg];ring
  intro x;rw[eg,L.row,AddMonoidHom.neg_apply,Int.cast_neg];ring

end Oda.Concrete.Smooth

