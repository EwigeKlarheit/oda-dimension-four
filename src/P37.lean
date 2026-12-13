import P36

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Grid
variable (F : Grid S i B X β o e r s H P Q a b c d)

variable {G : Tone}
include F

omit [Fintype I] in
theorem value (G : Tone) (h : S.sl i x=S.sl i o) :
    G x = G o + F.xi x * G e + F.yi x * G r + F.zi x * G s := by
  have he := congrArg G (F.expand h)
  simp only [map_add,map_zsmul] at he
  simpa only [zsmul_eq_mul] using he

omit [Fintype I] in
theorem cone
    (h₁ : G (X (F.l 0))≤G (X (F.l 1)))
    (h₂ : G (X (F.l 3))≤G (X (F.l 1)))
    (h₃ : G (X (F.l 5))≤G (X (F.l 1))) :
    0≤G e ∧ G r≤0 ∧ G s≤ -((b:ℝ)+d-1)*G r := by
  simp only [F.p0,F.p1,F.p3,F.p5,map_add,map_zsmul] at h₁ h₂ h₃
  simp only [zsmul_eq_mul] at h₃
  have p : 0≤G e := by linarith only [h₁]
  have q : G r≤0 := by linarith only [h₂]
  refine ⟨p,q,?_⟩
  linarith only [h₃,le_mul_of_one_le_left p (show (1:ℝ)≤a by exact_mod_cast F.ha),
    mul_nonpos_of_nonneg_of_nonpos (show 0≤(d:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast F.hd)) q]

omit [Fintype I] in
theorem lower (h : S.sl i x=S.sl i o) (hx : F.D x)
    (hc : 0≤G e ∧ G r≤0 ∧ G s≤ -((b:ℝ)+d-1)*G r) :
    G (X (F.l 1)) ≤ G x := by
  obtain ⟨hz,hp,hq⟩ := hx
  have h₁ := le_mul_of_one_le_left hc.1 (show (1:ℝ)≤F.xi x by exact_mod_cast hp)
  have h₂ := mul_le_mul_of_nonpos_right
    (show (F.yi x:ℝ)≤F.zi x*((b:ℝ)+d-1) by exact_mod_cast hq) hc.2.1
  have h₃ := mul_le_mul_of_nonpos_left hc.2.2 (Int.cast_nonpos.mpr hz)
  rw [F.value G h,F.p1,map_add]
  linarith only [h₁,h₂,h₃]

omit [Fintype I] in
theorem west (h : S.sl i x=S.sl i o) (hx : F.W x)
    (hp : 0≤G e) (hq : G r≤0) : G x ≤ G o+G r := by
  obtain ⟨hz,hx,hy⟩ := hx
  rw [F.value G h,hz,Int.cast_zero,zero_mul,add_zero]
  exact add_le_add (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hx) hp))
    (by simpa using mul_le_mul_of_nonpos_right (show (1:ℝ)≤F.yi x by exact_mod_cast hy) hq)

end Grid
end LastForty

end Oda.Concrete.Smooth
