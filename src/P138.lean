import P137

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

omit K A R [Fintype I] [Fintype α] in
theorem val_min (hx : Summit (S.zoneSites z i β) (F.scan p q l) x)
    (hy : S.LowSite z i β y) : F.val p q l x≤F.val p q l y := by
  rw [←F.scan_eq,←F.scan_eq]
  exact sub_le_sub_left (hx.2 y hy) _

omit K A R [Fintype I] [Fintype α] in
theorem val_max {δ : Bool} (hx : Summit (S.zoneSites z i δ) (-F.scan p q l) x)
    (hy : S.LowSite z i δ y) : F.val p q l y≤F.val p q l x := by
  rw [←F.val_opp,←F.val_opp]
  exact sub_le_sub (hx.2 y hy) le_rfl

/-- The two endpoints of the comparison (139), with colors exchanged,
give incompatible signs for the coefficient of 1-Z. -/
theorem no_opposite_oriented : False := by
  obtain ⟨l,u,D,G,W⟩ := F.two_sides K A R
  let M := (a:ℝ)*(d+c-1)-c+u-l
  let F' := (F.top E).complement
  have sum (x) : F.val 1 0 l x + F'.val a c u x=a+l+M*(1-(F.zi x:ℝ)) :=
    F.return_val _ _ _
  have hn : M≤0 := by
    obtain ⟨x,hx,h⟩ := F.start K A R D
    obtain ⟨y,hy,k⟩ := F'.belt_high G
    have v : F.zi y≤1 := by
      unfold F' at k
      rw [((F.top E).complement_coords y).1,(F.top_coords E y).1] at k;omega
    by_contra! pos
    have hp := mul_lt_mul_of_pos_left (Int.cast_lt.mpr (v.trans_lt h)) pos
    linarith only [hp,sum x,sum y,F.val_max hx hy.1,F'.val_min hy hx.1]
  obtain ⟨x,hx,h⟩ := F.belt_high D
  have fin := zoneSites_finite R.one β
  obtain ⟨y,hy,hg⟩ := fin.toFinset.exists_max_image (-F'.scan a c u)
    ⟨x,fin.mem_toFinset.mpr hx.1⟩
  have mx : Summit (S.zoneSites z i β) (-F'.scan a c u) y :=
    ⟨fin.mem_toFinset.mp hy,fun _ h=>hg _ (fin.mem_toFinset.mpr h)⟩
  have gt : F'.val a c u x<F'.val a c u y := by
    by_contra! bad
    have he : (-F'.scan a c u) y≤(-F'.scan a c u) x := by
      rw [←F'.val_opp,←F'.val_opp] at bad;linarith only [bad]
    exact h.not_gt (W x ⟨hx.1,fun _ h=>(mx.2 _ h).trans he⟩)
  have le := mul_le_mul_of_nonpos_left (Int.cast_le.mpr ((W y mx).le.trans h)) hn
  linarith only [sum x,sum y,gt,le,F.val_min hx mx.1]

omit K in
theorem no_opposite (p : F.Extreme (!β)) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,F',_,K'⟩ := F.normalize A R p
  exact F'.no_opposite_oriented K' A R

end Diagonal
end LastForty

end Oda.Concrete.Smooth
