import M141

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem not_sorted (D:Double X n t) (p:L4→+ℤ) (k:ℤ)
    (H:∀c x,S.Zone z i c (embed x)→highBit (p x-k)=(highBit (n x-t) ^^ c)):False:=by
  apply R.no_orders (A.up_bot R D) (A.up_top R D) (F:=asTone p)
  · rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
    rw[asTone_at,Int.cast_lt] at ex
    rw[asTone_at,Int.cast_le] at ey
    have u:=H false x (Zone.bot_equiv.mpr hx)
    have v:=H false y (Zone.bot_equiv.mpr hy)
    rw[(highBit_pos (n x-t)).mpr (by omega),Bool.xor_false,highBit_pos] at u
    rw[(highBit_neg (n y-t)).mpr (by omega),Bool.xor_false,highBit_neg] at v
    rw[asTone_at,asTone_at,Int.cast_lt]
    omega
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
  rw[asTone_at,Int.cast_lt] at ex
  rw[asTone_at,Int.cast_le] at ey
  have u:=H true (z-x) ((Zone.top_equiv R.one).mpr (by rwa[sub_sub_cancel]))
  have v:=H true (z-y) ((Zone.top_equiv R.one).mpr (by rwa[sub_sub_cancel]))
  rw[map_sub,map_sub,(highBit_neg (n z-n x-t)).mpr (by omega),Bool.xor_true,
    Bool.not_false,highBit_pos] at u
  rw[map_sub,map_sub,(highBit_pos (n z-n y-t)).mpr (by omega),Bool.xor_true,
    Bool.not_true,highBit_neg] at v
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff,asTone_at,asTone_at,
    Int.cast_lt];omega

theorem not_xor (D:Double X n t) (p:L4→+ℤ) (k:ℤ) (b:Bool)
    (H:∀c x,S.Zone z i c (embed x)→(highBit (n x-t) ^^ highBit (p x-k) ^^ b)≠c):False:=by
  cases b
  · apply A.not_sorted R D.flip p k
    intro c x hx
    rw[AddMonoidHom.neg_apply,show -n x- -(t+1)=1-(n x-t) by omega,highBit_reverse]
    have e:=H c x hx
    revert e;generalize highBit (n x-t)=a;generalize highBit (p x-k)=d
    cases a <;> cases d <;> cases c <;> decide
  apply A.not_sorted R D p k
  intro c x hx
  have e:=H c x hx
  revert e;generalize highBit (n x-t)=a;generalize highBit (p x-k)=d
  cases a <;> cases d <;> cases c <;> decide
end Team

end Oda.Concrete.Smooth

