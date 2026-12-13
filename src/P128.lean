import P127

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
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R
include K

open Tests39

theorem zones (hp : 0<p) (hq : 0<q) (D : F.belt z p q l)
    (hy : S.LowSite z i β y) (vy : F.val p q l y≤0 ∧ F.val p q l y≤p-q) :
    (1≤F.xi y ∧ F.Yv y≤0) ∨ (F.xi y≤0 ∧ 1≤F.Yv y) := by
  rcases lt_or_ge (F.zi y) 0 with lt|lt
  · exact .inl (F.go_down K hy lt)
  obtain ⟨T⟩ := F.rows A
  obtain ⟨x,hx,h⟩ := F.belt_low D
  obtain ⟨xp,xq⟩ := F.go_down K hx.1 h
  obtain ⟨u,v⟩ := F.bottom_strict A R hp hq hx
  exact .inr (T.cap hp hq hx.1 hy h lt xp xq ⟨u.le,v.le⟩ vy)

theorem switch_x (hp : 0<p) (hq : 0<q) (D : F.belt z p q l) :
    Turns (S.zoneSites z i β) (asTone P) (asTone P o) (F.scan p q l) := by
  obtain ⟨x,hx,h⟩ := F.belt_low D
  obtain ⟨y,hy,k⟩ := F.belt_high D
  obtain ⟨xp,xq⟩ := F.go_down K hx.1 h
  obtain ⟨u,v⟩ := F.bottom_strict A R hp hq hx
  obtain ⟨u',v'⟩ := F.bottom_strict A R hp hq hy
  obtain ⟨T⟩ := F.rows A
  have g := (T.cap hp hq hx.1 hy.1 h k xp xq ⟨u.le,v.le⟩ ⟨u'.le,v'.le⟩).1
  exact ⟨⟨x,hx,Int.cast_lt.mpr (sub_pos.mp (show 0<F.xi x from xp))⟩,
    ⟨y,hy,Int.cast_le.mpr (sub_nonpos.mp g)⟩⟩

omit A R K [Fintype I] [Fintype α] in
theorem x_high (h : asTone P o<asTone P x) : 1≤F.xi x :=
  (show 0<F.xi x from sub_pos.mpr (Int.cast_lt.mp h))
omit A R K [Fintype I] [Fintype α] in
theorem x_low (h : asTone P x≤asTone P o) : F.xi x≤0 :=
  sub_nonpos.mpr (Int.cast_le.mp h)

end Diagonal
end LastForty

end Oda.Concrete.Smooth
