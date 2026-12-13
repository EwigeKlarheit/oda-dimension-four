import M73

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Team.at_site (A:S.Team z i B N T X) (P:Pane X n t)
    {r s:ℤ} (eq:y=X P.a+r • P.e+s • P.f) (h:∀a,B a=c→N a y<T a) :
    B (P.atBit r s)≠c:=by
  intro hb
  have he:=P.excess r s (N (P.atBit r s)) (fun _ h=>A.below h)
  rw[←eq,(A.hit _).eq] at he
  exact he.not_gt (h _ hb)

theorem Team.coords [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (P:Pane X n t) (D:Double X n t) (hy:S.sl i y=0) (e:n y=t) :
    ∃r s:ℤ,y=X P.a+r • P.e+s • P.f:=by
  obtain ⟨l,hl⟩:=D.top
  obtain ⟨u,w,F⟩:=A.basis h₀ P hl
  have hr:S.row i (y-X P.a)=0:=by
    have :=(A.hit P.a).fit.1;unfold sl at *;rw [map_sub];omega
  refine ⟨u (y-X P.a),w (y-X P.a),?_⟩
  have hh:= F.expand _ hr
  rw [map_sub n,e,P.block.one,sub_self,zero_smul,add_zero] at hh
  rw[add_assoc,←hh];abel

theorem Team.colored [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (P:Pane X n t) (D:Double X n t) (Q:Pane X (-n) (-(t+1)))
    {m:ℤ} (hm:0<m) (hx:S.Zone z i c (embed x)) (he:n x=t+m) :
    ∃r s u w:ℤ, Rounded P x (X Q.a+u • Q.e+w • Q.f) m r s ∧ B (Q.atBit u w)≠c:=by
  obtain ⟨l,hl⟩:=D.top
  obtain ⟨y,r,s,F,hy,hn⟩:=A.round h₀ P hl hm hx.level he
  obtain ⟨u,w,eq⟩:=A.coords h₀ Q D.flip hy (by rw [AddMonoidHom.neg_apply,hn])
  refine ⟨r,s,u,w,by rwa[←eq], A.at_site Q eq ?_⟩
  intro a ha
  refine F.below (N a) (fun b=>(A.hit b).le a) ?_
  apply (A.valid a).site
  rwa [ha]

end Oda.Concrete.Smooth

