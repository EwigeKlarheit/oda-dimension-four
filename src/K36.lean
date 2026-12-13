import K35

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def Clearance (S : Smooth V I) (z : L4) (i j h k : I) :=
  ∀ A B : ℝ, 0≤A → 0≤B → ∃ a b c d : ℤ, S.Pos i j h k 1 2 a b ∧ S.Pos i j h k 2 1 c d ∧
    2*(A*(a+c)+B*(b+d))+(A+B) ≤ 2*(A*S.D z h+B*S.D z k)

omit [Fintype I] in
theorem Clearance.of_sites (X : S.Pos i j h k 1 2 a b) (Y : S.Pos i j h k 2 1 m n)
    (ha : a+m<S.D z h) (hb : b+n<S.D z k) : S.Clearance z i j h k := by
  refine fun A B hA hB => ⟨a,b,m,n,X,Y,?_⟩
  have h₁ : (a:ℝ)+m+1≤S.D z h := by exact_mod_cast (show a+m+1≤S.D z h by omega)
  have h₂ : (b:ℝ)+n+1≤S.D z k := by exact_mod_cast (show b+n+1≤S.D z k by omega)
  linarith [mul_le_mul_of_nonneg_left h₁ hA,mul_le_mul_of_nonneg_left h₂ hB]

omit [Fintype I] in
theorem Clearance.switch (X : S.Clearance z i j h k) : S.Clearance z j i h k := by
  intro A B hA hB
  obtain ⟨a,b,m,n,U,W,he⟩ := X A B hA hB
  exact ⟨m,n,a,b,W.switch,U.switch,by linarith⟩

omit [Fintype I] in
theorem Margin.clearance (X : S.Margin z i j h k) : S.Clearance z i j h k := by
  intro A B hA hB
  obtain ⟨a,b,U,he⟩ := X A B hA hB
  exact ⟨a,b,a,b,U (by omega) (by omega) rfl,U (by omega) (by omega) rfl,by linarith⟩
namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem gentle_y (hz : S.Near z i j) :
    ∃ m n, S.Pos i j h k 2 1 m n ∧ (m≤1 ∨ (m≤2 ∧ 4≤S.D z h)) ∧
      (n≤1 ∨ (n≤2 ∧ 4≤S.D z k)) := by
  rcases B.rate.eq_or_lt with hr|hr
  · obtain ⟨m,n,U,hm,hn⟩ := (B.reverse hr.symm).gentle_x hz.switch
    exact ⟨m,n,U.switch,by omega,by omega⟩
  rcases (B.positive hz).1 with ha|hb
  · exact B.gentle_def hz hr ha
  obtain ⟨n,m,U,hn,hm⟩ := B.swap.gentle_def hz hr hb
  exact ⟨m,n,U.swap,hm,hn⟩

theorem clearance (hz : S.Near z i j) : S.Clearance z i j h k := by
  obtain ⟨p,q,X,hu,hv⟩ := B.gentle_x hz
  obtain ⟨m,n,Y,hm,hn⟩ := B.gentle_y hz
  have := hz.high h;have := hz.high k
  exact Clearance.of_sites X Y (by omega) (by omega)

end Bend

end Oda.Concrete.Smooth

