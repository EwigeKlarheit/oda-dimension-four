import P130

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

omit A K R [Fintype I] [Fintype α] in
theorem tilt_bound {m : ℝ} (D : F.belt z p q l) (L : F.belt z p q m) : l≤m := by
  obtain ⟨x,hx,h⟩ := L.1
  obtain ⟨y,hy,k⟩ := D.2
  have h₁ := hx.2 _ hy.1
  have h₂ := hy.2 _ hx.1
  simp only [scan,tip_at] at h₁ h₂
  by_contra! hn
  linarith only [h₁,h₂,mul_pos (sub_pos.mpr hn) (sub_pos.mpr (k.trans_lt h))]

omit A K R [Fintype I] [Fintype α] in
theorem tilt_eq (D : F.belt z p q l) (M : Rise (S.zoneSites z i β) (-asTone H) (-asTone H o)) :
    M.slope (F.ray p q)=l := by
  have e : F.belt z p q (M.slope (F.ray p q)) := M.cross _
  exact le_antisymm (F.tilt_bound e D) (F.tilt_bound D e)

theorem exists_left (hp : 0<p) (hq : 0≤q) (D : F.belt z p q l) :
    ∃x,Summit (S.zoneSites z i (!β)) (-F.scan p q l) x ∧ F.xi x≤0 := by
  by_contra! bad
  have M := F.rise_low K A R
  obtain ⟨t,ht,l',L,N⟩ := disk_turns (V₁:=F.ray p q) (V₂:=F.ray 0 1) M
    (F.rise_other K A R) (by
      rw [F.tilt_eq D M]
      intro x hx
      exact Int.cast_lt.mpr (sub_pos.mp (bad x hx))) (by
      intro x hx
      exact Int.cast_le.mpr (sub_nonpos.mp (F.end_max K A R (M.cross _) hx)))
  rw [F.braid_ray] at L N
  have u : 0<(1-t)*p+t*0 := by rw [mul_zero,add_zero];exact mul_pos (sub_pos.mpr ht.2) hp
  have v : 0<(1-t)*q+t*1 := by
    rw [mul_one];exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hq) ht.1
  exact F.no_turn K A R u v L N

/-- (138), in the integral zone presentation. -/
theorem left_all (hp : 0<p) (hq : 0<q) (D : F.belt z p q l)
    (hx : Summit (S.zoneSites z i (!β)) (-F.scan p q l) x) : F.xi x≤0 := by
  by_contra! h
  obtain ⟨y,hy,k⟩ := F.exists_left K A R hp hq.le D
  exact F.no_turn K A R hp hq D ⟨⟨_,hx,Int.cast_lt.mpr (sub_pos.mp h)⟩,
    _,hy,Int.cast_le.mpr (sub_nonpos.mp k)⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
