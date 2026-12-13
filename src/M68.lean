import M67

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

structure Triad (S:Smooth V I) (i:I) (n:L4→+ℤ) (e f g:L4) (u w:L4→+ℤ) : Prop where
  re:S.row i e=0
  rf:S.row i f=0
  rg:S.row i g=0
  ne:n e=0
  nf:n f=0
  ng:n g=1
  ue:u e=1
  uf:u f=0
  ug:u g=0
  we:w e=0
  wf:w f=1
  wg:w g=0
  expand: ∀x:L4,S.row i x=0→x=u x • e+w x • f+n x • g

namespace Team
variable {c d l:α} (A:S.Team z i B N T X) (M:S.Board v i j h k)
    (D:Block X n t a b c d) (hl:n (X l)=t+1)
include A M D hl
theorem axes [Fintype α] (h₀:Fintype.card α=8) :
    ∃u w,Triad S i n (X b-X a) (X c-X a) (X l-X a) u w := by
  have H:=A.cloud h₀ M
  obtain ⟨f,ef,ex,em,ft⟩:=H.coordinates (A.label M D hl) (pre_distinct D l)
  let U:=S.tilt j h k
  have ht(q): S.row i (X q-X a)=0:=by
    have :=(A.hit q).fit.1;have :=(A.hit a).fit.1
    rw [map_sub];unfold sl at *;omega
  have ha:n (X a)=t:=D.one
  refine ⟨(f 1).comp (S.tilt j h k),(f 2).comp (S.tilt j h k), ht b,ht c,ht l,by rw[map_sub,D.two,ha,sub_self],
    by rw[map_sub,D.three,ha,sub_self],by rw[map_sub,hl,ha];omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw[AddMonoidHom.comp_apply,←tilt_sub,map_sub]
    have h₂:=ef 1 1; have h₁:=ef 1 0
    simp at h₂ h₁;rw[h₂,h₁,sub_zero]
  · rw[AddMonoidHom.comp_apply,←tilt_sub,map_sub]
    have h₂:=ef 1 2; have h₁:=ef 1 0
    simp at h₂ h₁;rw[h₂,h₁,sub_zero]
  · rw[AddMonoidHom.comp_apply,←tilt_sub,map_sub]
    have h₂:=ef 1 3; have h₁:=ef 1 0
    simp at h₂ h₁;rw[h₂,h₁,sub_zero]
  · rw[AddMonoidHom.comp_apply,←tilt_sub,map_sub]
    have h₂:=ef 2 1; have h₁:=ef 2 0
    simp at h₂ h₁;rw[h₂,h₁,sub_zero]
  · rw[AddMonoidHom.comp_apply,←tilt_sub,map_sub]
    have h₂:=ef 2 2; have h₁:=ef 2 0
    simp at h₂ h₁;rw[h₂,h₁,sub_zero]
  · rw[AddMonoidHom.comp_apply,←tilt_sub,map_sub]
    have h₂:=ef 2 3; have h₁:=ef 2 0
    simp at h₂ h₁;rw[h₂,h₁,sub_zero]
  intro r hr
  have hx:=ex (U r)
  have hm:=em (U r)
  rw[Fin.sum_univ_four,ft,M.tilt _ _ hr] at hx hm
  have he:f 0 (U r)= -(f 1 (U r)+f 2 (U r)+n r):=by
    have h0:U r 0=0:=rfl
    rw[h0] at hm;omega
  rw[he] at hx
  apply sub_eq_zero.mp
  apply M.inject
  · rw[map_sub,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,hr,ht,ht,ht]
    simp
  rw[map_sub,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,←tilt_sub,←tilt_sub,←tilt_sub]
  rw[AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    neg_smul,add_smul,U] at hx
  simp only [smul_sub];exact sub_eq_zero.mpr (hx.symm.trans (by abel!))

end Team

end Oda.Concrete.Smooth

