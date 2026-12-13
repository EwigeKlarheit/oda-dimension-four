import P135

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
theorem far_condition (x : L4) : asTone H o+1<asTone H x ↔ 1<F.zi x := by
  simp only [asTone_at,zi]
  rw [lt_sub_iff_add_lt]
  conv_rhs => lhs;rw [add_comm]
  exact_mod_cast Iff.rfl

/-- The endpoint hB>hA at c/d. Restricting the upper deck to x≤0
gives a closed interval IVT, avoiding a separate neighborhood argument
at ratio zero. -/
theorem far_end (D : F.belt z d c l)
    (hx : Summit (S.zoneSites z i (!β)) (-F.scan d c l) x) : 1<F.zi x := by
  have hp : (0:ℝ)<d := by exact_mod_cast (show 0<d from F.det.D)
  have hq : (0:ℝ)<c := by exact_mod_cast (show 0<c from F.det.C)
  have Q := F.rise_low K A R
  have J : F.belt z 1 0 (Q.slope (F.ray 1 0)) := Q.cross _
  obtain ⟨u,hu,ht⟩ := F.exists_left K A R zero_lt_one le_rfl J
  have h := F.level_zero K A R J ⟨⟨hu.1,ht⟩,fun _ h=>hu.2 _ h.1⟩
  have w : Summit (F.leftSites z) (-F.scan d c l) x :=
    ⟨⟨hx.1,F.left_all K A R hp hq D hx⟩,fun _ h=>hx.2 _ h.1⟩
  by_contra! bad
  have hn := le_of_not_gt (mt (F.far_condition x).mp bad.not_gt)
  have V : Rise (F.leftSites z) (asTone H) (asTone H o+1) :=
    ⟨(zoneSites_finite R.one (!β)).subset (fun _ h=>h.1),
      ⟨u,⟨hu.1,ht⟩,(F.far_condition u).mpr h⟩,⟨x,w.1,hn⟩⟩
  have endpt (y) (hy : Summit (F.leftSites z) (-F.scan d c l) y) :
      asTone H y≤asTone H o+1 := by
    by_contra! pos
    exact F.no_section K A R hp hq (by linarith) D ⟨⟨_,hy,pos⟩,_,w,hn⟩
  obtain ⟨t,ht,l',T,N⟩ := disk_turns (V₁:=F.ray 1 0) (V₂:=F.ray d c) Q V
    (fun x hx=>(F.far_condition x).mpr (F.level_zero K A R J hx))
    (by rw [F.tilt_eq D Q];exact endpt)
  rw [F.braid_ray] at T N
  have a := add_pos (mul_pos (sub_pos.mpr ht.2) (show (0:ℝ)<1 from zero_lt_one)) (mul_pos ht.1 hp)
  have b : 0<(1-t)*0+t*c := by rw [mul_zero,zero_add];exact mul_pos ht.1 hq
  exact F.no_section K A R a b (by linarith only [mul_pos (sub_pos.mpr ht.2) hq]) T N

end Diagonal
end LastForty

end Oda.Concrete.Smooth
