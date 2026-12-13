import P121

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

omit [Fintype I] in
theorem low_types (h : F.D x) : 1≤F.xi x ∧ F.Yv x≤0 :=
  ⟨h.2.1,sub_nonpos.mpr h.2.2⟩

omit [Fintype I] in
theorem W_types (h : F.W x) : F.xi x≤0 ∧ 1≤F.Yv x := by
  unfold Yv;rw [h.1,zero_mul,sub_zero];exact h.2

include K
omit [Fintype I] in
theorem go_down (hx : S.LowSite z i β x) (h : F.zi x<0) :
    1≤F.xi x ∧ F.Yv x≤0 :=
  F.low_types ((K.1 _ hx h.le).resolve_left (fun g=>h.ne g.1))

omit [Fintype I] in
theorem go_up (hx : S.LowSite z i (!β) x) (h : 1≤F.zi x) :
    (F.xi x≤0 ∧ F.Yv x<0) ∨ (1≤F.xi x ∧ 1≤F.Yv x ∧ F.zi x=1) := by
  have pair := K.2 x hx ((F.top_coords E x).1.trans_le (sub_nonpos.mpr h))
  unfold Yv
  have hb := F.det.B;have hd := F.det.D
  rcases pair with g|g
  · obtain ⟨e,u,v⟩ := F.top_good E g
    rw [e,one_mul];have := F.det.A;have := F.det.C;right;omega
  obtain ⟨_,u,v⟩ := F.top_bad E g
  have l := le_mul_of_one_le_left (show 0≤b+d-1 by omega) h
  left;omega

omit [Fintype I] in
theorem go_far (hx : S.LowSite z i (!β) x) (h : 1<F.zi x) :
    F.xi x≤0 ∧ F.Yv x<0 :=
  (F.go_up K hx h.le).resolve_right (fun g=>h.ne' g.2.2)

omit K in
omit [Fintype I] in
theorem belt_low (D : F.belt z p q l) :
    ∃x,Summit (S.zoneSites z i β) (F.scan p q l) x ∧ F.zi x<0 := by
  obtain ⟨x,hx,h⟩ := D.1
  exact ⟨x,hx,sub_neg.mpr (Int.cast_lt.mp (lt_of_neg_lt_neg h))⟩

omit K in
omit [Fintype I] in
theorem belt_high (D : F.belt z p q l) :
    ∃x,Summit (S.zoneSites z i β) (F.scan p q l) x ∧ 0≤F.zi x := by
  obtain ⟨x,hx,h⟩ := D.2
  exact ⟨x,hx,sub_nonneg.mpr (Int.cast_le.mp (le_of_neg_le_neg h))⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
