import K34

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

theorem gentle_neg (hz : S.Near z i j) (ha : a<0) :
    ∃ m n, S.Pos i j h k 1 2 m n ∧ (m≤1 ∨ (m≤2 ∧ 7≤S.D z h)) ∧
      (n≤1 ∨ (n≤2 ∧ 7≤S.D z k)) := by
  rcases B.negative_x hz ha with ⟨_,U⟩|⟨_,_,_,U⟩|⟨_,_,_,hg,U⟩
  · exact ⟨0,1,U,by omega,by omega⟩
  · exact ⟨1,1,U,by omega,by omega⟩
  exact ⟨2,1,U,by have := hz.high k;omega,by omega⟩

theorem gentle_x (hz : S.Near z i j) :
    ∃ m n, S.Pos i j h k 1 2 m n ∧ (m≤1 ∨ (m≤2 ∧ 7≤S.D z h)) ∧
      (n≤1 ∨ (n≤2 ∧ 7≤S.D z k)) := by
  by_cases ha : a<0
  · exact B.gentle_neg hz ha
  by_cases hb : b<0
  · obtain ⟨n,m,U,hn,hm⟩ := B.swap.gentle_neg hz hb
    exact ⟨m,n,U.swap,hm,hn⟩
  rcases (B.positive hz).2 with hc|hd
  · exact ⟨1,0,B.unit_x (by omega) hc,by omega,by omega⟩
  exact ⟨0,1,(B.swap.unit_x (by omega) hd).swap,by omega,by omega⟩

theorem gentle_def (hz : S.Near z i j) (hr : 1≤r) (ha : 1≤a) :
    ∃ m n, S.Pos i j h k 2 1 m n ∧ (m≤1 ∨ (m≤2 ∧ 4≤S.D z h)) ∧
      (n≤1 ∨ (n≤2 ∧ 4≤S.D z k)) := by
  by_cases hc : r≤c
  · exact ⟨1,0,B.good_y hr ha hc,by omega,by omega⟩
  obtain ⟨ha',hc'⟩ := B.deficient hr ha (by omega)
  by_cases hb : 0<b
  · by_cases hd : r≤d'
    · exact ⟨0,1,(B.swap.good_y hr hb hd).swap,by omega,by omega⟩
    obtain ⟨hb',hd'⟩ := B.swap.deficient hr hb (by omega)
    have hr' : 2≤r := by have := B.positive hz;omega
    obtain ⟨m,n,U,hm,hn⟩ := B.cheap_y hz (m:=1) (n:=1) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨m,n,U,by omega,by omega⟩
  have hp : 4≤S.D z h := by
    have hv := (B.depth hz).1
    rw [ha',one_mul] at hv
    have := mul_nonpos_of_nonpos_of_nonneg (show b≤0 by omega)
      (show 0≤S.D z k by have := hz.high k;omega)
    omega
  by_cases h₀ : 2≤r
  · exact ⟨2,0,B.bad_y h₀ ha' hc',by omega,by omega⟩
  have hd : 1≤d' := by have := B.positive hz;omega
  by_cases h₁ : b=0
  · exact ⟨1,1,B.mixed_y ha' hc' h₁ hd,by omega,by omega⟩
  have h₂ : b= -1 := by have := B.swap.coeff;omega
  exact ⟨2,1,B.minus_y (by omega) ha' hc' h₂ hd,by omega,by omega⟩

end Bend

end Oda.Concrete.Smooth

