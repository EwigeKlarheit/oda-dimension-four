import P120

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable {E : F.Extreme (!β)} (K : F.Oriented z E) {p q l : ℝ} {y : L4}

/- β maximizes the negative of n in (136); its opposite maximizes n. -/
def Y (_F : Diagonal S i B X β o e r s H P Q a b c d) := Q-(b+d-1) • H
def Yv (x : L4) := F.yi x-F.zi x*(b+d-1)
def ray (p q : ℝ) : Tone := (-p) • asTone P+q • asTone F.Y
def scan (p q l : ℝ) : Tone := tip (F.ray p q) (-asTone H) l
def val (p q l : ℝ) (x : L4) := p*F.xi x-q*F.Yv x + l*F.zi x
def belt (z : L4) (p q l : ℝ) :=
  Turns (S.zoneSites z i β) (-asTone H) (-asTone H o) (F.scan p q l)

omit [Fintype I] in
theorem Y_eq (x : L4) : F.Y x-F.Y o=F.Yv x := by
  simp only [Y,Yv,yi,zi,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
  ring

omit [Fintype I] in
theorem scan_eq (p q l : ℝ) (x : L4) :
    F.scan p q l o-F.scan p q l x=F.val p q l x := by
  unfold val
  rw [←F.Y_eq]
  simp only [scan,ray,tip_at,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,AddMonoidHom.smul_apply,
    asTone_at,xi,zi,smul_eq_mul]
  push_cast;ring

omit [Fintype I] in
theorem val_opp (p q l : ℝ) (x : L4) :
    (-F.scan p q l) x-(-F.scan p q l) o=F.val p q l x := by
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_sub_neg,F.scan_eq]

omit [Fintype I] in
theorem ladder (p q l : ℝ) :
    F.val p q l (X (F.l 0))=0 ∧ F.val p q l (X (F.l 1))=p ∧
    F.val p q l (X (F.l 2))= -q ∧ F.val p q l (X (F.l 3))=p-q ∧
    F.val p q l (X (F.l 5))=p*a+q*((d:ℝ)-1)+l := by
  simp only [val,Yv,xi,yi,zi,F.p0,F.p1,F.p2,F.p3,F.p5,map_add,map_zsmul,F.axes.ne,
    F.axes.nf,F.axes.ng,F.axes.ue,F.axes.uf,F.axes.ug,F.axes.we,F.axes.wf,F.axes.wg]
  simp only [zsmul_eq_mul,Int.cast_id]
  push_cast
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

omit [Fintype I] in
theorem loud (hp : 0<p) : S.Loud i (F.scan p q l) := by
  refine ⟨e,F.axes.re,?_⟩
  simp only [scan,ray,Y,tip_at,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,AddMonoidHom.smul_apply,
    AddMonoidHom.sub_apply,asTone_at,F.axes.ne,F.axes.ue,F.axes.we,smul_zero,sub_zero]
  simpa using hp.ne'

end Diagonal
end LastForty

end Oda.Concrete.Smooth
