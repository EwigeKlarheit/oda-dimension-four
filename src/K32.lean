import K31

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem good_y (hr : 1≤r) (ha : 1≤a) (hc : r≤c) : S.Pos i j h k 2 1 1 0 := by
  by_cases hf : 0≤c-r*a
  · exact B.base.along_i (B.minor hr) (B.top_step hf) (by omega) (by omega)
  have he : c-r*a= -1 := by have := B.coeff;omega
  apply B.base.blend (e:=2*r-2) (f:=c-r) (u:=2) (L:=r+c)
    B.center (B.minor hr) (B.steep he).1 (by omega) (by omega) (by omega) (by omega)
    <;> ring

theorem bad_y (hr : 2≤r) (ha : a=1) (hc : c=r-1) : S.Pos i j h k 2 1 2 0 := by
  have hf := (B.steep (by rw [ha,hc];omega)).1
  rw [show 1+c=r by omega] at hf
  apply B.base.blend (e:=r-2) (f:=r-2) (u:=3) (L:=2*r-1)
    B.center (B.minor (by omega)) hf (by omega) (by omega) (by omega) (by omega)
    <;> ring

theorem mixed_y (ha : a=1) (hc : c=r-1) (hb : b=0) (hd : 1≤d') :
    S.Pos i j h k 2 1 1 1 := by
  have hf := (B.steep (by rw [ha,hc];omega)).2 (by rw [hb,mul_zero];omega)
  have he := (B.swap.top_step (by rw [hb,mul_zero];omega)).swap
  rw [hb,mul_zero,sub_zero,ha,one_mul,add_zero] at hf
  rw [hb,add_zero] at he
  apply B.base.mix (n:=d') (m:=1) he hf (by omega) (by omega) hd <;> ring

theorem minus_y (hr : r=1) (ha : a=1) (hc : c=r-1) (hb : b= -1) (hd : 1≤d') :
    S.Pos i j h k 2 1 2 1 := by
  have hf := (B.steep (by rw [ha,hc];omega)).2 (by rw [hb,hr];omega)
  have he := (B.swap.minor hr.ge).swap
  rw [hb,hr,ha,one_mul,one_mul,show 1+(d'- -1)+ -1=d'- -1 by omega] at hf
  apply B.base.mix (n:=d'- -1) (m:=2) he hf (by omega) (by omega) (by omega) <;> ring

theorem deficient (hr : 1≤r) (ha : 1≤a) (hc : c<r) : a=1 ∧ c=r-1 := by
  have hv := B.coeff
  have hu := le_mul_of_one_le_right (show 0≤r by omega) ha
  have ha' : a=1 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left (show 2≤a by omega) (show 0≤r by omega)
    omega
  rw [ha',mul_one] at hv;omega

end Bend

end Oda.Concrete.Smooth

