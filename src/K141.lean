import K140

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
variable (B:S.Bend v w i j h k g l r a b c d')
include B
theorem at_two {u y:ℤ} (ht:0<t) (hs:0<s) (hu:t<1+2*b)
    (hg:s<1+r*(1-t)+2*d') (P:S.Pos i j h k u y 0 n) (hn:2≤n) :
    S.Pos i j h k t s 0 2 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := B.base.site t s 0 2
  obtain ⟨y,hy,_,_,hyh,hyk⟩ := P
  refine ⟨x,B.base.swap.roll.high_strict hk hh ?_ hy (by omega) hyh,hi,hj,hh,hk⟩
  intro e he
  rcases B.brim he.swap with rfl|rfl|rfl|rfl
  · exact hi.trans_gt ht
  · exact hj.trans_gt hs
  · rw [B.high,hi,hj,hh,hk,mul_zero];omega
  rw [B.side,hi,hh,hk,mul_zero];omega

omit [Fintype I] in
theorem axis_bound (P:S.Pos i j h k 1 2 0 n) : 0≤b ∧ 1≤d' ∧ 1≤n := by
  obtain ⟨h₁,h₂⟩ := B.lower P
  rw [mul_zero] at h₁
  rw [sub_self,mul_zero,mul_zero] at h₂
  have hd:=pos_of_mul_pos_left (show 0<d'*n by omega) P.nn.2.2.2
  have hn:=pos_of_mul_pos_right (show 0<d'*n by omega) hd.le
  exact ⟨nonneg_of_mul_nonneg_left (show 0≤b*n by omega) hn,hd,hn⟩

theorem old_x (hz:S.Near z i j) (A:S.Tight z i j h m x) (hh:S.sl h x=0) :
    S.Stroll i j h k x := by
  obtain ⟨hb,hd,_⟩:=B.axis_bound (A.on_grid hh k)
  have hk:=(A.fixed (B.swap.unit_x hb hd).swap hh.ge).2
  rcases hb.eq_or_lt with he|hb'
  · subst b;exact B.old_axis hz A hh hk hd
  have hm : m=0 := by
    have := B.swap.coeff
    have hu:=le_mul_of_one_le_right B.rate (show 1≤b by omega)
    obtain ⟨p,q,P,hp,_⟩ := B.cheap_y hz le_rfl (n:=2) (by decide)
      (by rw [mul_zero];omega) (by rw [mul_zero];omega)
    have := A.low_y P;have := A.min_pos;omega
  subst m
  obtain ⟨u,y,Q,P,hu⟩ := B.base.reach_min A
  have he := (B.lower Q).1
  rw [mul_zero] at he
  have := pos_of_mul_pos_right (show 0<b*u by omega) hb
  have U := B.at_two (t:=1) (s:=2) (by decide) (by decide) (by omega)
    (by rw [sub_self,mul_zero];omega) P (by omega)
  have := (A.fixed U hh.ge).2
  omega
end Bend

end Oda.Concrete.Smooth

