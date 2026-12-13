import M68

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

structure Pane (X:α→L4) (n:L4→+ℤ) (t:ℤ) where
  a:α
  b:α
  c:α
  d:α
  block:Block X n t a b c d
  corner:X a+X d=X b+X c

namespace Pane
variable (P:Pane X n t)

def e := X P.b-X P.a
def f := X P.c-X P.a

theorem d_eq: X P.d = X P.a+P.e+P.f:=by
  have he:=P.corner
  unfold e f;rw[show X P.d=X P.b+X P.c-X P.a by rw[←he];abel];abel

def swap : Pane X n t:=⟨P.a,P.c,P.b,P.d,P.block.diag,by rw[P.corner,add_comm (X P.b)]⟩

def opp : Pane X n t:=⟨P.d,P.b,P.c,P.a,P.block.opposite,by rw[add_comm (X P.d),P.corner]⟩

end Pane

theorem Team.pane [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (D:Double X n t) : Nonempty (Pane X n t):=by
  obtain ⟨_,_,_,_,M⟩:=S.basis_at i
  obtain ⟨_,_,_,_,E⟩:=make_block (A.four h₀ D)
  obtain ⟨_,hl⟩:= D.top
  obtain ⟨a,b,c,d,ha,hb⟩:=A.shape M E hl h₀
  exact ⟨⟨a,b,c,d,ha,hb⟩⟩

theorem Team.basis [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (P:Pane X n t) {l:α} (hl:n (X l)=t+1): ∃u w,S.Triad i n P.e P.f (X l-X P.a) u w:=by
  obtain ⟨_,_,_,_,M⟩:=S.basis_at i
  exact A.axes M P.block hl h₀

theorem Team.howe_full [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8) :
    ∃n t,Double X n t ∧ Nonempty (Pane X n t) ∧ Nonempty (Pane X (-n) (-(t+1))):=by
  obtain ⟨n,t,D⟩:=A.howe h₀
  exact ⟨n,t,D,A.pane h₀ D,A.pane h₀ D.flip⟩

end Oda.Concrete.Smooth

