import M117

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


def UnitGap (x y:L4):Prop:=∃q:L4→+ℤ,q (y-x)=1

omit [Fintype I] in
theorem Carries.gap {D:Swing (S.plank i j t 0) U r F b} (H:Carries D) :
    UnitGap D.lo D.hi:=by
  obtain ⟨v,h,k,Y⟩:=H
  change ∃q:L4→+ℤ,q D.step=1
  rcases Y.moves with he|he
  · exact ⟨-S.row k,by rw[he,AddMonoidHom.neg_apply,S.coeff_unit Y.k0];norm_num⟩
  exact ⟨S.row k,by rw[he,map_neg,S.coeff_unit Y.k0];norm_num⟩

theorem UnitGap.symm (H:UnitGap x y) : UnitGap y x:=by
  obtain ⟨q,hq⟩:=H
  exact ⟨-q,by rw [AddMonoidHom.neg_apply,←map_neg,neg_sub,hq]⟩

theorem UnitGap.along (H:UnitGap x y) (he:y=x+a • f) (ha:0≤a):a=1:=by
  obtain ⟨q,hq⟩:=H
  rw[he,add_sub_cancel_left,map_zsmul,zsmul_eq_mul,Int.cast_id] at hq
  have hu:=Int.le_of_dvd (show 0<(1:ℤ) by decide) (show a∣1 from ⟨_,hq.symm⟩)
  have hn:a≠0:=by rintro rfl;simp at hq
  omega

theorem Swing.steep (D:Swing A U r F b) (J:Swing E U s (-F) l)
    (O:Orders A U r F) (he:D.step=e ∨ D.step= -e):
    aiming U (-F) l J.rate e≠0:=by
  intro hh
  change directed l J.forward e=0 at hh
  have hu:J.forward e=0:=by cases l <;>simpa [directed] using hh
  have ha:=J.against' D O
  rcases he with he|he
  · rw [he,hu] at ha;exact ha.false
  rw [he,map_neg,hu,neg_zero] at ha;exact ha.false

end Oda.Concrete.Smooth

