import P142

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
namespace Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b c d t' : ℤ} {n n' : L4 →+ ℤ}

variable [Fintype α] (A : S.Team z i B N T X) (R : S.Outside z i)
  (L : Pane X n t) (U : Pane X (-n) (-(t+1)))
include A R

include L U in
theorem plane_basis : ∃a b c d,Base L U a b c d := by
  have h₀ := U.block.one
  have h₁ := U.block.two
  have h₂ := U.block.three
  simp only [AddMonoidHom.neg_apply,neg_inj] at h₀ h₁ h₂
  obtain ⟨u,v,M⟩ := A.basis (A.card R) L h₀
  obtain ⟨p,q,J⟩ := A.basis (A.card R) U (l:=L.a)
    (by rw [AddMonoidHom.neg_apply,L.block.one];omega)
  have he : U.e=u U.e • L.e+v U.e • L.f := by
    have e : n U.e=0 := by rw [Pane.e,map_sub,h₁,h₀,sub_self]
    have g := M.expand _ (A.row_diff U.b U.a)
    change U.e=u U.e • L.e+v U.e • L.f+n U.e • _ at g
    rw [e,zero_smul,add_zero] at g;exact g
  have hf : U.f=u U.f • L.e+v U.f • L.f := by
    have e : n U.f=0 := by rw [Pane.f,map_sub,h₂,h₀,sub_self]
    have g := M.expand _ (A.row_diff U.c U.a)
    change U.f=u U.f • L.e+v U.f • L.f+n U.f • _ at g
    rw [e,zero_smul,add_zero] at g;exact g
  refine ⟨_,_,_,_,he,hf,?_⟩
  have a := congrArg p he
  have b := congrArg p hf
  have c := congrArg q he
  have d := congrArg q hf
  simp only [map_add,map_zsmul,J.ue,J.uf,J.we,J.wf] at a b c d
  simp only [zsmul_eq_mul,Int.cast_id] at a b c d
  have g : (u U.e*v U.f-v U.e*u U.f)*(p L.e*q L.f-p L.f*q L.e)=1 := by
    have k := congrArg₂ (fun x y:ℤ=>x*y) a d
    have l := congrArg₂ (fun x y:ℤ=>x*y) b c
    dsimp only at k l
    linarith only [k,l]
  exact unit (.inl g)

end Normalize
end LastForty

end Oda.Concrete.Smooth
