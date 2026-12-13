import P15

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}
namespace Square
variable (F : Square S i B X β o e r s H P Q 1 1 1 2)
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem minus (W : F.Band z) (U : F.Reach z 2)
    (hx : S.LowSite z i β x) (h : F.zi x<0) : x=o+e-r-r-s := by
  obtain ⟨y,hy,hk,hj⟩ := U
  obtain ⟨_,_,_,_,hz,_⟩ := F.narrow A W hx h hy hk hj
  obtain ⟨p,q⟩ := F.lower_edge A ⟨_,hy,hk,hj⟩ hx ((W _ hx h.le).resolve_left (fun f=>h.ne f.1))
  rw [hz] at q
  have he := F.expand ((Zone.shelf hx).trans (F.origin A).symm)
  rw [p,q,hz] at he
  rw [he]
  rw [show (-1:ℤ)*(1+2-1)= -(1+1) by decide,neg_smul,add_smul,one_smul,one_smul,neg_smul,one_smul]
  abel

omit [Fintype I] in
theorem first (hw : S.LowSite z i β (o+e-r-r-s))
    (hx : S.LowSite z i β x) (hy : F.W x) : x=o+r := by
  obtain ⟨hz,hp,hq⟩ := hy
  have a₁ := F.strict A 0 4 (by decide)
  have a₂ := F.true_site A 0 F.b0 hw
  have a₃ := F.true_site A 0 F.b0 hx
  have a₄ := F.strict A 0 2 (by decide)
  have b₁ := F.strict A 3 7 (by decide)
  have b₂ := F.true_site A 3 F.b3 hw
  have b₃ := F.true_site A 3 F.b3 hx
  have b₄ := F.strict A 3 1 (by decide)
  have b₅ := F.strict A 3 2 (by decide)
  simp only [F.p0,F.p1,F.p2,F.p3,F.p4,F.p7,map_add,map_sub,map_zsmul]
    at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
  simp only [zsmul_eq_mul,Int.cast_id] at b₁
  have he := F.expand ((Zone.shelf hx).trans (F.origin A).symm)
  have hh := he
  rw [hz,zero_smul,add_zero] at hh
  rw [hh,map_add,map_add,map_zsmul,map_zsmul] at a₃ b₃
  simp only [zsmul_eq_mul,Int.cast_id] at a₃ b₃
  let L := N (F.l 0)
  let M := N (F.l 3)
  have hn : L e≤2*L r := by unfold L;omega
  have hr : M e≤M r := by unfold M;omega
  have hp' : 0 < 2*F.xi x+F.yi x := by
    have h := mul_le_mul_of_nonpos_left hn hp
    have hl : L r < 0 := by unfold L;omega
    by_contra! bad
    have g := mul_nonneg_of_nonpos_of_nonpos bad hl.le
    unfold L at h g
    linarith only [a₃,h,g]
  have hq' : F.xi x+F.yi x < 2 := by
    have h := mul_le_mul_of_nonneg_left hr (show 0≤1-F.xi x by omega)
    have hl : 0 < M r := by unfold M;omega
    by_contra! bad
    have g := mul_le_mul_of_nonneg_right bad hl.le
    unfold M at h g
    linarith only [b₃,h,g]
  rw [show F.xi x=0 by omega,show F.yi x=1 by omega,one_smul,zero_smul,add_zero] at hh
  exact hh

end Square
end LastForty

end Oda.Concrete.Smooth
