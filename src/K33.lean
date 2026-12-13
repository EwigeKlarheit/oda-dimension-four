import K32

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def Cheap (S : Smooth V I) (i j h k : I) (t s m n : ℤ) :=
  ∃ a b, S.Pos i j h k t s a b ∧ a≤m ∧ b≤n

omit [Fintype I] in
theorem Cheap.swap (U : S.Cheap i j h k t s m n) : S.Cheap i j k h t s n m := by
  obtain ⟨a,b,P,ha,hb⟩:=U
  exact ⟨b,a,P.swap,hb,ha⟩

omit [Fintype I] in
theorem Cheap.switch (U : S.Cheap i j h k t s m n) : S.Cheap j i h k s t m n := by
  obtain ⟨a,b,P,ha,hb⟩:=U
  exact ⟨a,b,P.switch,ha,hb⟩

namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem negative_cost (hz : S.Near z i j) (ha : a<0)
    (hm : 0≤m) (hn : 0≤n) (hU : 0≤a*m+b*n) (hT : 1≤c*m+d'*n) :
    S.Cheap i j h k 1 2 m n := by
  have he := (B.negative hz ha).1
  have hp : 1≤n := by
    by_contra! h'
    rw [show n=0 by omega,mul_zero,he] at hU
    rw [show n=0 by omega,show m=0 by omega,mul_zero,mul_zero] at hT;omega
  rcases B.negative_x hz ha with ⟨_,U⟩|⟨hd,_,_,U⟩|⟨_,hc,hd,_,U⟩
  · exact ⟨0,1,U,hm,hp⟩
  · have hu := mul_nonpos_of_nonpos_of_nonneg hd hn
    have := pos_of_mul_pos_right (show 0<c*m by omega) (show 0≤c by omega)
    exact ⟨1,1,U,by omega,hp⟩
  rw [hc,hd] at hT;exact ⟨2,1,U,by omega,hp⟩

theorem cheap_x (hz : S.Near z i j) (hm : 0≤m) (hn : 0≤n)
    (hU : 0≤a*m+b*n) (hT : 1≤c*m+d'*n) : S.Cheap i j h k 1 2 m n := by
  by_cases ha : a<0
  · exact B.negative_cost hz ha hm hn hU hT
  by_cases hb : b<0
  · exact (B.swap.negative_cost hz hb hn hm (by omega) (by omega)).swap
  rcases (show 0<c*m ∨ 0<d'*n by omega) with h₁|h₂
  · have hc := pos_of_mul_pos_left h₁ hm
    exact ⟨1,0,B.unit_x (by omega) hc,pos_of_mul_pos_right h₁ hc.le,hn⟩
  have hd := pos_of_mul_pos_left h₂ hn
  exact ⟨0,1,(B.swap.unit_x (by omega) hd).swap,hm,pos_of_mul_pos_right h₂ hd.le⟩

end Bend

end Oda.Concrete.Smooth

