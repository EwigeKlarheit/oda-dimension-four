import K33

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

omit [Fintype I] in
theorem Near.switch (hz : S.Near z i j) : S.Near z j i := ⟨hz.wj,hz.wi,hz.high⟩
namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem high_cost (hr : 1≤r) (hm : 1≤m) (hn : 0≤n) (ha : 1≤a)
    (hU : 1≤a*m+b*n) (hT : r≤c*m+d'*n) : S.Cheap i j h k 2 1 m n := by
  by_cases hc : r≤c
  · exact ⟨1,0,B.good_y hr ha hc,hm,hn⟩
  obtain ⟨ha',hc'⟩ := B.deficient hr ha (by omega)
  by_cases hv : 2≤r ∧ 2≤m
  · exact ⟨2,0,B.bad_y hv.1 ha' hc',hv.2,hn⟩
  have he : 1≤d'*n := by
    rcases (show r=1 ∨ m=1 by omega) with h₁|h₂
    · rw [hc',h₁,sub_self,zero_mul] at hT;omega
    rw [hc',h₂,mul_one] at hT;omega
  have hd : 1≤d' := pos_of_mul_pos_left he hn
  have hn' : 1≤n := pos_of_mul_pos_right he (show 0≤d' by omega)
  rcases lt_trichotomy b 0 with hb|hb|hb
  · have hb' : b= -1 := by have := B.swap.coeff;omega
    rw [ha',hb'] at hU
    exact ⟨2,1,B.minus_y (by omega) ha' hc' hb' hd,by omega,hn'⟩
  · exact ⟨1,1,B.mixed_y ha' hc' hb hd,hm,hn'⟩
  by_cases h₁ : r≤d'
  · exact ⟨0,1,(B.swap.good_y hr hb h₁).swap,by omega,hn'⟩
  obtain ⟨hb',hd'⟩ := B.swap.deficient hr hb (by omega)
  have hr' : 2≤r := by omega
  refine ⟨1,1,?_,hm,hn'⟩
  apply B.base.mix (n:=2) (m:=1) (B.bad_y hr' ha' hc')
    (B.swap.bad_y hr' hb' hd').swap (by omega) (by omega) (by omega) <;> ring

theorem cheap_y (hz : S.Near z i j) (hm : 0≤m) (hn : 0≤n)
    (hU : 1≤a*m+b*n) (hT : r≤c*m+d'*n) : S.Cheap i j h k 2 1 m n := by
  rcases B.rate.eq_or_lt with hr|hr
  · exact ((B.reverse hr.symm).cheap_x hz.switch hm hn (by omega) hU).switch
  rcases (show 0<a*m ∨ 0<b*n by omega) with h₁|h₂
  · have ha := pos_of_mul_pos_left h₁ hm
    exact B.high_cost hr (pos_of_mul_pos_right h₁ ha.le) hn ha hU hT
  have hb := pos_of_mul_pos_left h₂ hn
  exact (B.swap.high_cost hr (pos_of_mul_pos_right h₂ hb.le) hm hb (by omega) (by omega)).swap

end Bend

end Oda.Concrete.Smooth

