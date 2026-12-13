import M161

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
theorem Zone.diff {b:Bool} (hx:S.Zone z i c (embed x)) (hy:S.Zone z i b (embed y)):
    S.row i (x-y)=0:=by
  have :=hx.level;have :=hy.level;rw[map_sub];unfold sl at *;omega

theorem RingChange.horizontal [Fintype α] (K:S.RingChange z i c n t F)
    (A:S.Team z i B N T X) (R:S.Outside z i) (D:Double X n t) (P:Pane X n t)
    (hf:S.Loud i F):F P.e≠0 ∨ F P.f≠0:=by
  by_contra! hn
  obtain ⟨a,ha⟩:=D.top
  obtain ⟨u,w,M⟩:=A.basis (A.card R) P ha
  have eq(x)(hx:S.row i x=0):F x=(n x:ℝ)*F (X a-X P.a):=by
    have h:=congrArg F (M.expand x hx)
    simp only [map_add,map_zsmul,hn.1,hn.2,smul_zero,zero_add] at h
    rw[zsmul_eq_mul] at h
    exact h
  obtain ⟨⟨x,⟨hx,h₁⟩,e⟩,y,⟨hy,h₂⟩,d⟩:=K
  have hd:=eq (x-y) (Zone.diff (c:=c) (b:=c) hx hy)
  rw[map_sub,map_sub,Int.cast_sub,le_antisymm (h₂ x hx) (h₁ y hy),sub_self] at hd
  rw[asTone_at] at e d
  have hh : F (X a-X P.a)=0:=(mul_eq_zero.mp hd.symm).resolve_left (sub_ne_zero.mpr (d.trans_lt e).ne')
  obtain ⟨v,hv,ne⟩:=hf
  exact ne (by rw[eq v hv,hh,mul_zero])

def cap (P:Pane X n t) (F:Tone) := max 0 (F P.e)+max 0 (F P.f)

theorem Pane.cover (P:Pane X n t) (F:Tone) {a:ℝ} (h:∀x,F (X x)≤a):
    F (X P.a)+cap P F≤a:=by
  have h₁:F P.e=F (X P.b)-F (X P.a):=map_sub _ _ _
  have h₂:F P.f=F (X P.c)-F (X P.a):=map_sub _ _ _
  have h₃:F (X P.d)=F (X P.a)+F P.e+F P.f:=by rw[P.d_eq,map_add,map_add]
  unfold cap
  rw[max_def,max_def];split <;> split <;> linarith only [h₁,h₂,h₃,h P.a,h P.b,h P.c,h P.d]

end Oda.Concrete.Smooth

