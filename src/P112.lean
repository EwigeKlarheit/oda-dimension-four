import P111

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

def Wide (S : Smooth V I) (i j h k : I) (d : ℤ) : Prop :=
  ∃n,2≤n ∧ S.Pos i j h k n 0 0 d

def Shift (S : Smooth V I) (i j h k : I) (x : L4) : Prop :=
  1≤S.sl j x ∧ (S.sl h x=0 ∨ S.sl h x=1) ∧ ¬Wide S i j h k 0 ∧
  (Wide S i j h k 1 ∨ (S.sl h x=1 ∧ (∀u∈S.deck i 1,S.sl j u≤S.sl j x*S.sl h u) ∧
    ∃ u∈S.deck i 1,S.sl j u=0 ∧ S.sl h u=1))

def Basic (S : Smooth V I) (j h : I) (x : L4) :=
  S.sl j x=1 ∧ S.sl h x=0 ∨ S.sl j x=0 ∧ S.sl h x=1

def Simple (S : Smooth V I) (i j h k : I) (t : ℤ) (x : L4) : Prop :=
  Basic S j h x ∨ (t=1 ∧ (Shift S i j h k x ∨ Shift S i h j k x))

omit [Fintype I] in
theorem Simple.swap (a : Simple S i j h k t x) : Simple S i h j k t x := by
  rcases a with (a|a)|⟨t,b⟩
  · exact .inl (.inr a.symm)
  · exact .inl (.inl a.symm)
  exact .inr ⟨t,b.symm⟩

omit [Fintype I] in
theorem Wide.swap (M : Wide S i j h k d) : Wide S i h j k d := by
  obtain ⟨n,l,x,hx,hi,hj,hh,hk⟩ := M
  exact ⟨n,l,x,hx,hi,hh,hj,hk⟩

theorem Wide.transfer {u : V} {l : I} {n a b m : ℤ}
    (U : S.Shelter v u i j k h l n a b m) (he : n+a=1)
    (hc : Wide S i j h k 1) : Wide S i j h l 0 := by
  obtain ⟨q,hq,x,hx,hi,hj,hh,hk⟩ := hc
  have nn := (S.sl_iff _).mp hx l
  rw [U.eq,hi,hj,hh,hk,mul_zero,mul_zero] at nn
  have ha : a≤0 := by have := U.width;omega
  exact ⟨q,hq,x,hx,hi,hj,hh,by
    rw [U.eq,hi,hj,hh,hk,mul_zero,mul_zero]
    linarith only [nn,he,mul_le_mul_of_nonpos_left (show 1≤q by omega) ha]⟩

theorem Wide.backward {u : V} {l : I} {n a b m : ℤ}
    (U : S.Shelter v u i j k h l n a b m) (he : n+a=1)
    (hc : Wide S i j h l 1) : Wide S i j h k 0 := by
  obtain ⟨q,hq,x,hx,hi,hj,hh,hl⟩ := hc
  have nn := (S.sl_iff _).mp hx k
  rw [U.eq,hi,hj,hh,mul_zero,mul_zero] at hl
  have ha : a≤0 := by have := U.width;omega
  exact ⟨q,hq,x,hx,hi,hj,hh,by
    linarith only [nn,hl,he,mul_le_mul_of_nonpos_left (show 1≤q by omega) ha]⟩

end Edge35

end Oda.Concrete.Smooth
