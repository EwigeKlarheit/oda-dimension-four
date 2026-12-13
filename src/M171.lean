import M170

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

theorem Stack.links_aux [Fintype α] {l:Bool} (L:Stack B P Q l) (A:S.Team z i B N T X)
    (R:S.Outside z i):
    ∃a b c d : ℤ,(∀r:L4→+ℤ,r Q.e= -a*r P.e-b*r P.f) ∧
      (∀r:L4→+ℤ,r Q.f=c*r P.e+d*r P.f) ∧ (b*c-a*d=1 ∨ b*c-a*d= -1):=by
  obtain ⟨u,w,M⟩:=A.basis (A.card R) P L.height
  obtain ⟨U,W,J⟩:=A.basis (A.card R) Q L.mirror.height
  let a:ℤ:= -u Q.e
  let b:ℤ:= -w Q.e
  let c:ℤ:= u Q.f
  let d:ℤ:= w Q.f
  have H (r:L4→+ℤ)(x:L4)(h:S.row i x=0)(e:n x=0):r x=u x*r P.e+w x*r P.f:=by
    have e₁:=congrArg r (M.expand x h)
    rw[e,zero_smul,add_zero,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at e₁
    exact e₁
  have q1(r:L4→+ℤ):r Q.e= -a*r P.e-b*r P.f:=by
    rw[H r Q.e (A.row_diff Q.b Q.a) L.horiz.1]
    dsimp[a,b];ring
  have q2(r:L4→+ℤ):r Q.f=c*r P.e+d*r P.f:=
    H r Q.f (A.row_diff Q.c Q.a) L.horiz.2
  have h₁:=q1 U;have h₂:=q1 W;have h₃:=q2 U;have h₄:=q2 W
  rw[J.ue] at h₁;rw[J.we] at h₂;rw[J.uf] at h₃;rw[J.wf] at h₄
  refine ⟨a,b,c,d,q1,q2,?_⟩
  have e:(b*c-a*d)*(U P.e*W P.f-U P.f*W P.e)=1:=by
    have k:=congrArg₂ (fun x y:ℤ => x*y) h₁ h₄
    have l:=congrArg₂ (fun x y:ℤ => x*y) h₂ h₃
    dsimp only at k l
    linarith only [k,l]
  exact (Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left (by rw[e];exact isUnit_one :
      IsUnit ((b*c-a*d)*(U P.e*W P.f-U P.f*W P.e)))))

end Oda.Concrete.Smooth

