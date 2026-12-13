import P128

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

theorem no_turn (hp : 0<p) (hq : 0<q) (D : F.belt z p q l)
    (M : Turns (S.zoneSites z i (!β)) (asTone P) (asTone P o) (-F.scan p q l)) :
    False := by
  have hl := F.tilt_positive K A R D hp.le hq.le (add_pos hp hq)
  obtain ⟨g,s,_,t,_⟩ := F.ladder p q l
  have he : ∃w,S.sl i w=0 ∧ F.val p q l w=min 0 (p-q) := by
    rcases le_total 0 (p-q) with l|l
    · exact ⟨_,(A.hit _).fit.1,g.trans (min_eq_left l).symm⟩
    exact ⟨_,(A.hit _).fit.1,t.trans (min_eq_right l).symm⟩
  obtain ⟨w,hw,h⟩ := he
  refine double_cap (G:= -asTone F.Y) R (F.loud hp) hw ((A.hit (F.l 1)).fit.1)
    (F.switch_x K A R hp hq D) M ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,v⟩ := F.bottom_strict A R hp hq hx
    have e := lt_min u v
    rw [←h,←F.scan_eq,←F.scan_eq] at e
    linarith only [e]
  · intro x hx
    have e := F.other_strict A R hp.le hq.le hl hx
    rw [←F.val_opp] at e s
    linarith only [e,s]
  · have pos (x) (hx : x∈ZoneCap (S.zoneSites z i β) (F.scan p q l) w) :=
      F.zones K A R hp hq D (y:=x) hx.1 (by
        apply le_min_iff.mp
        rw [←h,←F.scan_eq,←F.scan_eq];exact sub_le_sub_left hx.2 _)
    intro x hx y hy
    have a := F.x_high hx.2;have b := F.x_low hy.2
    have u := pos _ hx.1;have v := pos _ hy.1
    exact neg_lt_neg (Int.cast_lt.mpr (by have := F.Y_eq x;have := F.Y_eq y;omega))
  rw [neg_neg]
  have pos (x) (hx : x∈ZoneCap (S.zoneSites z i (!β)) (-F.scan p q l) (X (F.l 1))) :=
    F.other_pair K A hp hq.le hl.le (x:=x) hx.1 (by
      rw [←F.val_opp] at s ⊢;linarith only [s,hx.2])
  intro x hx y hy
  have a := F.x_high hx.2;have b := F.x_low hy.2
  have u := pos _ hx.1;have v := pos _ hy.1
  exact Int.cast_lt.mpr (by have := F.Y_eq x;have := F.Y_eq y;omega)

end Diagonal
end LastForty

end Oda.Concrete.Smooth
