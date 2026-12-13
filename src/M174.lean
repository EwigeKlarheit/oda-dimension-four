import M173

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Pane.one_false [Fintype α] (P:Pane X n t) (A:α→Bool)
    (h:∃! a,n (X a)=t ∧ A a=false):levelwt A X n t=3:=by
  obtain ⟨y,⟨hy,ha⟩,uniq⟩:=h
  have aux(x:α)(hx:n (X x)=t)(e:x≠y):A x=true:=by
    cases eq:A x
    · exact False.elim (e (uniq x ⟨hx,eq⟩))
    exact rfl
  have hb:=aux P.a P.block.one
  have hc:=aux P.b P.block.two
  have hd:=aux P.c P.block.three
  have he:=aux P.d P.block.four
  rw[P.block.count A]
  rcases (P.block.all _).mp hy with rfl|rfl|rfl|rfl
  · rw[ha,hc P.block.ab.symm,hd P.block.ac.symm,he P.block.ad.symm];rfl
  · rw[ha,hb P.block.ab,hd P.block.bc.symm,he P.block.bd.symm];rfl
  · rw[ha,hb P.block.ac,hc P.block.bc,he P.block.cd.symm];rfl
  rw[ha,hb P.block.ad,hc P.block.bd,hd P.block.cd];rfl

theorem Team.three_wedge [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (D:Double X n t) (h:∃! a,n (X a)=t ∧ B a=false):
    ∃(Y:Pane X n t) (Z:Pane X (-n) (-(t+1))) (p q:L4→+ℤ) (a b c d:ℤ),
      S.Wedge z i B Y Z p q a b c d:=by
  obtain ⟨P⟩:=A.pane (A.card R) D
  obtain ⟨Q⟩:=A.pane (A.card R) D.flip
  have e:=P.one_false B h
  obtain ⟨P,hp⟩:=P.align B false e
  obtain ⟨Q,hq⟩:=Q.align B true (by have :=A.sumwt R D;change _=1;omega)
  exact Stack.wedge (P:=P) (Q:=Q) ⟨D,rfl,rfl,hp,hq⟩ A R

end Oda.Concrete.Smooth

