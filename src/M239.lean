import M238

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

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}
omit [Fintype I] in
theorem RingChange.inverse (hr:m= -n) (one:S.D z i=1)
    (M:S.RingChange z i true m s (-F)):
    Turns (S.deck i 1) (asTone n) ((n z+s:ℤ):ℝ) F:=by
  have aux(x)(hx:Summit (S.RingSites z i true) (-F) x):
      Summit (S.deck i 1) F (z-x):=by
    have e:=(Tests39.summit_flip (F:=-F) one (z-x)).mpr (by rw[sub_sub_cancel];exact hx)
    rwa[neg_neg] at e
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩:=M
  refine ⟨⟨_,aux x hx,?_⟩,_,aux y hy,?_⟩
  · rw[asTone_at,Int.cast_lt,hr,AddMonoidHom.neg_apply] at ex
    rw[asTone_at,Int.cast_lt,map_sub];omega
  rw[asTone_at,Int.cast_le,hr,AddMonoidHom.neg_apply] at ey
  rw[asTone_at,Int.cast_le,map_sub];omega


theorem RingChange.join_step (hr:m= -n) (R:S.Outside z i)
    (K:S.RingChange z i false n t F) (M:S.RingChange z i true m s (-F)) (hf:S.Loud i F)
    (G:Tone) :
    ∃x₀ x₁ y₀ y₁,S.JoinStep z i false n m t s F x₀ x₁ y₀ y₁ ∧
      0≤grade (asTone n) G (x₀,x₁)+grade (asTone m) G (y₀,y₁):=by
  have rA:S.RingSites z i false = S.deck i 0:=by ext x;exact Zone.bot_equiv
  have h₁:Turns (S.deck i 0) (asTone n) (t:ℝ) F:=by rw[←rA];exact K
  obtain ⟨⟨a,b⟩,⟨c,d⟩,W⟩:=strides_tied R hf h₁ (RingChange.inverse hr R.one M) G
  obtain ⟨⟨⟨ha,ea⟩,⟨hb,eb⟩⟩,⟨⟨hc,ec⟩,⟨hd,ed⟩⟩,ac,ad,bc,bd,le,h⟩:=W
  dsimp only [asTone_at] at ea eb ec ed ac ad bc bd h
  rw[Int.cast_le] at ea ec
  rw[Int.cast_lt] at eb ed
  refine ⟨a,b,z-c,z-d,⟨⟨NearLip.bot ha,NearLip.bot hb,ea,eb⟩,
    ⟨NearLip.top hc R.one,NearLip.top hd R.one,
      by rw[hr,AddMonoidHom.neg_apply,map_sub];omega,
      by rw[hr,AddMonoidHom.neg_apply,map_sub];omega⟩,
    by rw[map_sub];linarith only [ac],by rw[map_sub];linarith only [ad],
    by rw[map_sub];linarith only [bc],by rw[map_sub];linarith only [bd],?_⟩,?_⟩
  · rcases h with ⟨e,f⟩|e
    · exact .inl ⟨e,by rw[map_sub,map_sub,f]⟩
    exact .inr (by rw[e];abel)
  have e:grade (asTone m) G (z-c,z-d)= -grade (asTone n) G (c,d):=by
    simp only [grade,hr,asTone_at,AddMonoidHom.neg_apply,map_sub,Int.cast_neg]
    rw[show -↑(n z)- -↑(n d)-(-↑(n z)- -↑(n c))=(n d:ℝ)-↑(n c) by ring,
       show G z-G d-(G z-G c)= -(G d-G c) by ring,neg_div]
  rw[e];linarith only [le]

end Oda.Concrete.Smooth

