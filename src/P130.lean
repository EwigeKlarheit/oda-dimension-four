import P129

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

theorem end_max (D : F.belt z 0 1 l)
    (hx : Summit (S.zoneSites z i (!β)) (-F.scan 0 1 l) x) : F.xi x≤0 := by
  by_contra! h
  have hl := F.tilt_positive K A R D le_rfl zero_le_one (by norm_num)
  obtain ⟨y,hy,hn⟩ := F.above A R E
  obtain ⟨u,v⟩ := F.other_above K A hx.1 h
  have g := (F.go_far K hy hn).2
  have e : F.val 0 1 l y≤F.val 0 1 l x := by
    rw [←F.val_opp,←F.val_opp];exact sub_le_sub (hx.2 y hy) le_rfl
  unfold val at e
  linarith only [e,(Int.cast_lt_zero.mpr g : (F.Yv y:ℝ)<0),
    (Int.cast_pos.mpr (show 0<F.Yv x from u) : (0:ℝ)<F.Yv x),
    mul_lt_mul_of_pos_left (Int.cast_lt.mpr (v.trans_lt hn)) hl]

theorem rise_other : Rise (S.zoneSites z i (!β)) (asTone P) (asTone P o) := by
  obtain ⟨x,hx,g⟩ := F.V_site A R E K
  obtain ⟨y,hy,h⟩ := F.above A R E
  have l := (F.go_far K hy h).1
  have u := (F.top_good E g).2.1
  have v : 0<F.xi x := by have := F.det.A;have := F.det.C;omega
  exact ⟨zoneSites_finite R.one _,⟨x,hx,Int.cast_lt.mpr (sub_pos.mp v)⟩,
    ⟨y,hy,Int.cast_le.mpr (sub_nonpos.mp l)⟩⟩

omit K A R [Fintype I] [Fintype α] in
theorem braid_ray (p q r s t : ℝ) :
    braid (F.ray p q) (F.ray r s) t = F.ray ((1-t)*p+t*r) ((1-t)*q+t*s) := by
  apply AddMonoidHom.ext
  intro x
  simp only [braid_at,ray,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  ring

end Diagonal
end LastForty

end Oda.Concrete.Smooth
