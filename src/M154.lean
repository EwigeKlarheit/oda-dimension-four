import M153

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

def planeObj (P:Pane X n t) (Q:Pane X m s) (p:L4→+ℤ):L4→+ℤ:=
  p - p (X Q.a-X P.a) • n

def sumPos (P:Pane X n t) (p:L4→+ℤ):ℤ:= max 0 (p P.e)+max 0 (p P.f)
def guide (P:Pane X n t) (Q:Pane X m s) (p:L4→+ℤ) :L4→+ℤ:=
  planeObj P Q p - sumPos Q p • n

theorem guide_at (P:Pane X n t) (Q:Pane X m s) (p:L4→+ℤ) (d:L4):
    guide P Q p d=p d+(p (X P.a)-p (X Q.a)-sumPos Q p)*n d:=by
  unfold guide planeObj
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,map_sub]
  simp only [zsmul_eq_mul,Int.cast_id];ring

theorem sum_pos (P:Pane X n t) (p:L4→+ℤ) : 0≤sumPos P p:=by unfold sumPos;omega
theorem sum_hit (P:Pane X n t) (p:L4→+ℤ) :
    ∃a,n (X a)=t ∧ p (X a)=p (X P.a)+sumPos P p:=by
  have h : p (X P.d)=p (X P.a)+p P.e+p P.f:=by rw[P.d_eq,map_add,map_add]
  have h₁:p P.e=p (X P.b)-p (X P.a):=map_sub _ _ _
  have h₂:p P.f=p (X P.c)-p (X P.a):=map_sub _ _ _
  unfold sumPos
  by_cases a:0≤p P.e
  · by_cases b:0≤p P.f
    · exact ⟨P.d,P.block.four,by omega⟩
    exact ⟨P.b,P.block.two,by omega⟩
  by_cases b:0≤p P.f
  · exact ⟨P.c,P.block.three,by omega⟩
  exact ⟨P.a,P.block.one,by omega⟩

omit [Fintype I] in
theorem Spear.negative (H:S.Spear z i c X P.a p):p P.e<0 ∧ p P.f<0:=by
  have h:=H.rest _ P.block.ab.symm;have g:=H.rest _ P.block.ac.symm
  rw [Pane.e,Pane.f,map_sub,map_sub];omega

omit [Fintype I] in
theorem Stack.gap (L:Stack B P Q c) (H:S.Spear z i c X P.a p):
    0<p (X P.a)-p (X Q.a)-sumPos Q p:=by
  obtain ⟨a,ha,he⟩:=sum_hit Q p
  have hne:a≠P.a:=by
    rintro rfl
    have h:=L.mirror.height;omega
  have :=H.rest _ hne
  omega

end Oda.Concrete.Smooth

