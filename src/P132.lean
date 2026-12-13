import P131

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

def leftSites (z : L4) := {x∈S.zoneSites z i (!β) | F.xi x≤0}

theorem level_zero (D : F.belt z 1 0 l)
    (hx : Summit (F.leftSites z) (-F.scan 1 0 l) x) : 1<F.zi x := by
  obtain ⟨u,hu,lt⟩ := F.exists_left K A R zero_lt_one le_rfl D
  obtain ⟨y,hy,h⟩ := F.V_site A R E K
  obtain ⟨t,g,_⟩ := F.top_good E h
  have p : F.val 1 0 l y≤F.val 1 0 l x := by
    rw [←F.val_opp,←F.val_opp];exact sub_le_sub ((hu.2 y hy).trans (hx.2 _ ⟨hu.1,lt⟩)) le_rfl
  have hl := F.tilt_positive K A R D zero_le_one le_rfl (by norm_num)
  have hp : 0<F.xi y := by have := F.det.A;have := F.det.C;omega
  by_contra! bad
  unfold val at p
  linarith only [p,mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (bad.trans_eq t.symm)) hl.le,
    (Int.cast_pos.mpr hp : (0:ℝ)<F.xi y),
    (Int.cast_nonpos.mpr hx.1.2 : (F.xi x:ℝ)≤0)]

theorem left_summit (hp : 0<p) (hq : 0<q) (D : F.belt z p q l)
    (hx : Summit (F.leftSites z) (-F.scan p q l) x) :
    Summit (S.zoneSites z i (!β)) (-F.scan p q l) x := by
  obtain ⟨u,hu,lt⟩ := F.exists_left K A R hp hq.le D
  exact ⟨hx.1.1,fun y hy=>(hu.2 y hy).trans (hx.2 _ ⟨hu.1,lt⟩)⟩

theorem start (D : F.belt z 1 0 l) :
    ∃x,Summit (S.zoneSites z i (!β)) (-F.scan 1 0 l) x ∧ 1<F.zi x := by
  obtain ⟨x,hx,h⟩ := F.exists_left K A R zero_lt_one le_rfl D
  exact ⟨x,hx,F.level_zero K A R D ⟨⟨hx.1,h⟩,fun y hy=>hx.2 y hy.1⟩⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
