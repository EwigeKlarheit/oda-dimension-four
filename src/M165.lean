import M164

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

omit [Fintype I] in
theorem Stack.pull_order (L:Stack B P Q c) {D E:Set L4} (T:Orders D (asTone m) (s:ℝ) G)
    (sub:∀x∈E,z-x∈D): Orders E (asTone n) ((n z+s:ℤ):ℝ) (-G):=by
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
  rw[asTone_at,Int.cast_lt] at ex
  rw[asTone_at,Int.cast_le] at ey
  have h:=T (z-x) ⟨sub x hx,by rw[asTone_at,Int.cast_lt,L.row,AddMonoidHom.neg_apply,map_sub];omega⟩
    (z-y) ⟨sub y hy,by rw[asTone_at,Int.cast_le,L.row,AddMonoidHom.neg_apply,map_sub];omega⟩
  rw[map_sub,map_sub] at h
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply];linarith

omit [Fintype I] in
theorem Loud.rev (h:S.Loud i F):S.Loud i (-F):=by
  obtain ⟨x,hx,e⟩:=h;exact ⟨x,hx,by rw[AddMonoidHom.neg_apply];exact neg_ne_zero.mpr e⟩

theorem Stack.no_plate [Fintype α] (L:Stack B P Q false) (A:S.Team z i B N T X)
    (R:S.Outside z i) (K:S.RingChange z i false n t F)
    (M:S.RingChange z i true m s (-F)) (hf:S.Loud i F)
    (C:Orders (S.plate z i false F (X P.a)) (asTone n) (t:ℝ) G)
    (D:Orders (S.plate z i true (-F) (X Q.a)) (asTone m) (s:ℝ) G):False:=by
  have rA:S.RingSites z i false = S.deck i 0:=by ext x;exact Zone.bot_equiv
  have h₁:Turns (S.deck i 0) (asTone n) (t:ℝ) F:=by rw[←rA];exact K
  have h₂:=L.inverse R.one M
  have left(x)(hx:Summit (S.deck i 0) F x):F (X P.a)<F x:=
    L.beyond A R K M hf (by rw[rA];exact hx)
  have right(x)(hx:Summit (S.deck i 1) F x):F (z-X Q.a)<F x:=by
    have e:=L.mirror.beyond A R M (by rw[neg_neg];exact K) hf.rev
      (x:=z-x) ((Tests39.summit_flip (F:=-F) R.one x).mp (by rw[neg_neg];exact hx))
    rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub] at e
    rw[map_sub];linarith
  have OA:=C.narrow (show crown (S.deck i 0) F ⊆ S.plate z i false F (X P.a) from
    fun x hx=>⟨by rw[rA];exact hx.1,(left x hx).le⟩)
  have OE:=L.pull_order D (z:=z) (E:=crown (S.deck i 1) F) (by
    intro x hx
    refine ⟨(Tests39.flip R.one _).mp hx.1,?_⟩
    have e:=right x hx;rw[map_sub] at e
    rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub];linarith)
  obtain ⟨v,j,h,k,U⟩:=loud_roof hf
  obtain ⟨x,hx,_⟩:=h₁.1
  obtain ⟨y,hy,_⟩:=h₂.1
  apply U.flank.block R (U.facet (.inl rfl) h₁) (U.facet (.inr rfl) h₂)
  · apply C.narrow
    intro d hd;exact ⟨by rw[rA];exact S.shelf_deck _ _ _ hd,
      U.pad h₁ h₂ OA OE (.inl rfl) (A.hit P.a).fit.1 hx (left x hx) hd⟩
  apply L.pull_order D
  intro d hd
  refine ⟨(Tests39.flip R.one _).mp (S.shelf_deck _ _ _ hd),?_⟩
  have hj:S.sl i (z-X Q.a)=1:=by rw[S.sl_sub,R.one,(A.hit Q.a).fit.1,sub_zero]
  have e:=U.pad h₁ h₂ OA OE (.inr rfl) hj hy (right y hy) hd
  rw[map_sub] at e
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub];linarith

end Oda.Concrete.Smooth

