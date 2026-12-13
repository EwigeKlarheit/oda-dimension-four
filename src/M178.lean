import M177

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
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem expand (x:L4) (level:S.row i x=0) :
    ∃v:ℤ,w x=b*u x-a*v ∧
      ∀r:L4→+ℤ,r x=r P.e*u x+r P.f*v+(r (X Q.a)-r (X P.a))*n x:=by
  obtain ⟨U,W,M⟩:=A.basis (A.card R) P L.board.height
  have H (r:L4→+ℤ):r x=r P.e*U x+r P.f*W x+(r (X Q.a)-r (X P.a))*n x:=by
    have e:=congrArg r (M.expand x level)
    simp only [map_add,map_zsmul,map_sub] at e
    simp only [zsmul_eq_mul,Int.cast_id] at e
    linarith only [e]
  have e:=H u
  rw[L.ue,L.uf,L.ug] at e
  have f:u x=U x:=by linarith only [e]
  refine ⟨W x,?_,by rw[f];exact H⟩
  have g:=H w;rw[L.we,L.wf,L.wg,←f] at g
  linarith only [g]

theorem at_site {h:Bool} (hx:S.Zone z i h (embed x)):
    ∃v:ℤ,w x-w (X P.a)=b*(u x-u (X P.a))-a*v ∧
      ∀r:L4→+ℤ,r x-r (X P.a)=r P.e*(u x-u (X P.a))+r P.f*v+(r (X Q.a)-r (X P.a))*(n x-t):=by
  have e:S.row i (x-X P.a)=0:=by
    have h₀:=hx.level;have h₁:=(A.hit P.a).fit.1
    rw[map_sub];unfold sl at *;omega
  obtain ⟨v,h₀,h₁⟩:=L.expand A R _ e
  simp only [map_sub,P.block.one] at h₀ h₁
  exact ⟨v,h₀,h₁⟩
end Lane

end Oda.Concrete.Smooth

