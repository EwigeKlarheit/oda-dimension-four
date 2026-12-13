import M219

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

theorem Curb.axes [Fintype α] (L:Curb B P Q ξ) (A:S.Team z i B N T X) (R:S.Outside z i):
    ∃ p q u w,S.Lines i B P Q ξ p q u w:=by
  obtain ⟨u,q,h⟩:=A.basis (A.card R) P L.height
  obtain ⟨w,p,k⟩:=A.basis (A.card R) Q L.mirror.height
  exact ⟨p,q,u,w,L,h,k⟩

omit [Fintype I] in
theorem Triad.shared {g h j:L4} (D:S.Triad i n x y g u q) (F:S.Triad i n x y h w p)
    (hx:S.row i j=0) (e:n j=0):q j=p j:=by
  have H:=D.expand _ hx
  rw[e,zero_smul,add_zero] at H
  have k:=congrArg p H
  rw[map_add,map_zsmul,map_zsmul,F.we,F.wf] at k
  simpa using k.symm

theorem Curb.orient [Fintype α] (L:Curb B P Q ξ) (A:S.Team z i B N T X) (R:S.Outside z i):
    ∃ (P':Pane X n t) (Q':Pane X m s),∃p q u w,
    S.Lines i B P' Q' ξ p q u w ∧ 0≤p P'.e ∧ 0≤q Q'.e:=by
  obtain ⟨p,q,u,w,H⟩:=L.axes A R
  obtain ⟨P',p',q',u',w',K,h⟩ : ∃(P':Pane X n t),∃p q u w,
      S.Lines i B P' Q ξ p q u w ∧ 0≤p P'.e:=by
    by_cases hp:0≤p P.e
    · exact ⟨P,p,q,u,w,H,hp⟩
    obtain ⟨p',q',u',w',K⟩:=L.first.axes A R
    have e:=H.top.shared K.top H.bot.re L.mirror.horiz.1
    exact ⟨_,_,_,_,_,K,by rw[P.step_e,map_neg,←e];omega⟩
  by_cases hq:0≤q' Q.e
  · exact ⟨P',Q,p',q',u',w',K,h,hq⟩
  obtain ⟨p₁,q₁,u₁,w₁,J⟩:=K.L.second.axes A R
  have e:=K.bot.shared J.bot K.top.re L.horiz.1
  have r:=K.top.expand _ K.bot.re
  rw[K.L.mirror.horiz.1,zero_smul,add_zero] at r
  have eq:=congrArg p₁ r
  have ei:=congrArg p' r
  have hg:p₁ Q.e=0:=by simpa only[Q.step_e,map_neg,neg_eq_zero] using J.top.we
  have hf:p₁ Q.f=1:=by simpa only[Q.step_f] using J.top.wf
  rw[map_add,map_zsmul,map_zsmul,hg,hf] at eq
  rw[map_add,map_zsmul,map_zsmul,K.top.we,K.top.wf] at ei
  exact ⟨_,_,_,_,_,_,J,by rw[eq,←ei];exact h,by rw[Q.step_e,map_neg,←e];omega⟩

end Oda.Concrete.Smooth

