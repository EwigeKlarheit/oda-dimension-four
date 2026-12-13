import L58

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

theorem Shelter.margin (U:S.Shelter v w i j h k l n a b e)
    (R:S.Outside z i) (ht:S.Tall i) (hb:0≤n+a+b) (he:e=0) : 0<n+a+b:=by
  by_contra! hn
  have h₀:n+a+b=0:=by omega
  obtain ⟨x,hx,xi,xj⟩:=R.high_flank ht U.base.flank
  obtain ⟨y,hy,yi,yh⟩:=R.high_flank ht U.base.rotate.flank
  have hh:=(S.sl_iff _).mp hx
  have hj:=(S.sl_iff _).mp hy
  have a₁:=U.lower U.base.unit
  rw [mul_zero,add_zero,mul_zero,add_zero,mul_one] at a₁
  have h₁:=U.eq x;rw [xi,he,zero_mul,mul_one] at h₁
  have h₂:=U.eq y;rw [yi,he,zero_mul,mul_one] at h₂
  have h₃:b=0:=by
    have hl:b≤0:=by omega
    linarith only [h₀,h₁,hh l,hh h,mul_le_mul_of_nonpos_left xj hl,hl]
  rw [h₃] at h₂
  linarith only [h₂,hj l,yh,h₀,h₃]
namespace Triangle
variable (T:S.Triangle v y₁ y₂ i k g h j 1 c d')
include T

theorem same_pole (hc:c=0) (U:S.Shelter v w i j h k l n a b e):
    ∃ y u:V,∃m,S.Triangle w y u i k g l j 1 m d':=by
  obtain ⟨y,u,m,A⟩:=T.swap.same_slope hc U.top.switch.rotate.swap
  exact ⟨y,u,m,A.swap⟩

theorem ridge_ends (hd:0≤d') (hc:c=0) (U:S.Shelter v w i j h k l n a b e):
    S.Pos i j h k 1 1 (n+a+b) 0 ∧ S.Pos i j h k 1 1 (n+a+b+e*d') d':=by
  obtain ⟨_,_,_,A⟩:=T.same_pole hc U
  constructor
  · simpa using U.upper (A.bridge hd)
  simpa using U.upper (A.across hd)

end Triangle

end Oda.Concrete.Smooth

