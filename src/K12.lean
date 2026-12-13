import K11

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def Cmp (S : Smooth V I) (i j h k : I) (a b : ℤ) :=
  ∀ ⦃t s : ℤ⦄, 1≤t → 1≤s → t+s=3 → S.Pos i j h k t s a b

def Covers (S : Smooth V I) (i j h k : I) (m n : ℤ) :=
  ∃ a b, S.Cmp i j h k a b ∧ a≤m ∧ b≤n

def PairedList (S : Smooth V I) (i j h k : I) :=
  ∀ ⦃t s a b : ℤ⦄, t+s=3 → S.Pos i j h k t s a b → S.Covers i j h k a b

def Margin (S : Smooth V I) (z : L4) (i j h k : I) :=
  ∀ A B : ℝ, 0≤A → 0≤B → ∃ a b, S.Cmp i j h k a b ∧
    4*(A*a+B*b)+(A+B) ≤ 2*(A*S.D z h+B*S.D z k)

structure Near (S : Smooth V I) (z : L4) (i j : I) : Prop where
  wi : S.D z i=3
  wj : S.D z j=3
  high (r : I) : 3≤S.D z r

omit [Fintype I]

theorem Cmp.swap (C : S.Cmp i j h k a b) : S.Cmp i j k h b a :=
  fun _ _ ht hs he => (C ht hs he).swap

theorem Covers.swap (C : S.Covers i j h k a b) : S.Covers i j k h b a := by
  obtain ⟨m,n,U,hm,hn⟩:=C
  exact ⟨n,m,U.swap,hn,hm⟩

theorem PairedList.swap (C : S.PairedList i j h k) : S.PairedList i j k h :=
  fun _ _ _ _ he hp => (C he hp.swap).swap

theorem Margin.swap (C : S.Margin z i j h k) : S.Margin z i j k h := by
  intro A B hA hB
  obtain ⟨m,n,U,he⟩ := C B A hB hA
  exact ⟨n,m,U.swap,by linarith⟩

theorem Cmp.margin (C : S.Cmp i j h k a b) (ha : 2*a<S.D z h) (hb : 2*b<S.D z k) :
    S.Margin z i j h k := by
  refine fun A B hA hB => ⟨a,b,C,?_⟩
  have h₁ : 2*(a:ℝ)+1≤S.D z h := by exact_mod_cast (show 2*a+1≤S.D z h by omega)
  have h₂ : 2*(b:ℝ)+1≤S.D z k := by exact_mod_cast (show 2*b+1≤S.D z k by omega)
  linarith [mul_le_mul_of_nonneg_left h₁ hA,mul_le_mul_of_nonneg_left h₂ hB]

end Oda.Concrete.Smooth

