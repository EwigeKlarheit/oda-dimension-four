import M157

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

namespace Stack
variable (L:Stack B P Q c)
include L

theorem high_low (x:L4) : t<n x ↔ m x≤s:=by
  rw[L.row,L.base,AddMonoidHom.neg_apply];omega

theorem low_high (x:L4) : n x≤t ↔ s<m x:=by
  rw[L.row,L.base,AddMonoidHom.neg_apply];omega

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem rises (b:Bool): Rise (S.RingSites z i b) (asTone n) (t:ℝ):=by
  obtain ⟨x,hx,ex⟩:=A.level_top R L.D b
  obtain ⟨y,hy,ey⟩:=A.level_bot R L.D b
  exact ⟨finite_ring R.one b,⟨x,hx,Int.cast_lt.mpr ex⟩,y,hy,Int.cast_le.mpr ey⟩

theorem high_aim (H:S.Spear z i c X P.a p)
    (hx:Summit (S.RingSites z i c) (asTone (guide P Q p)) x):t<n x:=by
  obtain ⟨y,hy,_,e⟩:=L.rise_site A R H
  have he:=hx.2 _ hy
  rw[asTone_at,asTone_at,Int.cast_le] at he
  exact lt_of_not_ge fun h=>(L.lower_sign H hx.1 h).not_ge (e.trans he)

theorem high_other (H:S.Spear z i c X P.a p)
    (hx:Summit (S.RingSites z i (!c)) (-asTone (guide P Q p)) x):t<n x:=by
  obtain ⟨y,hy,e⟩:=L.fall_site A R H
  have he:=hx.2 _ hy
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_le_neg_iff,
    asTone_at,asTone_at,Int.cast_le] at he
  exact lt_of_not_ge fun h=>e.not_ge ((L.other_sign A R H hx.1 h).trans he)

end Stack

end Oda.Concrete.Smooth

