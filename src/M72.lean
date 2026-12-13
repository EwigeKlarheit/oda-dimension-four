import M71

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
theorem Team.row_diff (A:S.Team z i B N T X) (a b:α):S.row i (X a-X b)=0:=by
  have :=(A.hit a).fit.1;have :=(A.hit b).fit.1
  rw [map_sub];unfold sl at *;omega

omit [Fintype I] in
theorem Zone.level (H:S.Zone z i c (embed x)):S.sl i x=0:=by
  have he:=H.1;rw[val_int,Int.cast_eq_zero] at he;exact he

theorem Team.round [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (P:Pane X n t) {l:α} (hl:n (X l)=t+1) {m:ℤ} (hm:0<m)
    (hx:S.sl i x=0) (he:n x=t+m) :
    ∃y r s, Rounded P x y m r s ∧ S.sl i y=0 ∧ n y=t+1:=by
  obtain ⟨u,w,G⟩:=A.basis h₀ P hl
  let d:=x-X P.a
  have hi:S.row i d=0:=by
    have :=(A.hit P.a).fit.1;rw[show d=x-X P.a from rfl,map_sub]
    unfold sl at *;omega
  have hh:n d=m:=by dsimp only [d];rw[map_sub,he,P.block.one];ring
  obtain ⟨a,r,hr,hr',ha⟩:=integer_round (u d) m hm
  obtain ⟨b,s,hs,hs',hb⟩:=integer_round (w d) m hm
  refine ⟨X l+a • P.e+b • P.f,r,s,⟨hm,⟨hr,hr'⟩,⟨hs,hs'⟩,?_⟩,?_,?_⟩
  · have h:=G.expand d hi;rw[hh] at h
    rw[smul_add,smul_add,←mul_smul,←mul_smul,ha,hb,add_smul,add_smul,sub_smul,one_smul]
    rw[show x+(m • X P.a-X P.a)=d+m • X P.a by dsimp[d];abel]
    rw[smul_sub] at h
    calc
      _ = (u d • P.e+w d • P.f+(m • X l-m • X P.a)) +m • X P.a+r • P.e+s • P.f:=by abel
      _ = _:=by rw[←h]
  · rw[sl,map_add,map_add,map_zsmul,map_zsmul,G.re,G.rf,smul_zero,smul_zero,add_zero,add_zero]
    exact (A.hit l).fit.1
  rw[map_add,map_add,map_zsmul,map_zsmul,G.ne,G.nf,smul_zero,smul_zero,add_zero,add_zero,hl]

end Oda.Concrete.Smooth

