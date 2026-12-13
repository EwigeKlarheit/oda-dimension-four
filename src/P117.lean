import P116

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable {l : I} {u : L4}

def Ramp (S : Smooth V I) (i j h : I) (x : L4) :=
  S.sl h x=1 ∧ (∀u∈S.deck i 1,S.sl j u≤S.sl j x*S.sl h u) ∧
    ∃ u∈S.deck i 1,S.sl j u=0 ∧ S.sl h u=1

omit [Fintype I] in
theorem Ramp.same (D : Ramp S i j h x) (E : Ramp S i j h u)
    (hx : x∈S.deck i 1) (hu : u∈S.deck i 1) :
    S.sl j x=S.sl j u ∧ S.sl h x=S.sl h u := by
  have g := D.2.1 _ hu
  have f := E.2.1 _ hx
  rw [E.1,mul_one] at g
  rw [D.1,mul_one] at f
  exact ⟨le_antisymm f g,D.1.trans E.1.symm⟩

omit [Fintype I] in
theorem Ramp.different (D : Ramp S i j h x) (E : Ramp S i h j u) : False := by
  obtain ⟨z,hz,hj,hh⟩ := D.2.2
  have g := E.2.1 _ hz
  rw [hj,hh,mul_zero] at g;omega

omit [Fintype I] in
theorem Shift.strip (W : ¬Wide S i j h k 1)
    (D : Shift S i j h k x ∨ Shift S i h j k x) :
    Ramp S i j h x ∨ Ramp S i h j x := by
  rcases D with d|d
  · exact .inl (d.2.2.2.resolve_left W)
  exact .inr (d.2.2.2.resolve_left (fun h=>W h.swap))

omit [Fintype I] in
theorem Shift.short (D : Shift S i j h k x ∨ Shift S i h j k x) :
    ¬Wide S i j h k 0 := by
  rcases D with d|d
  · exact d.2.2.1
  exact fun h=>d.2.2.1 h.swap

theorem paired {v' : V} {n a b m : ℤ}
    (U : S.Shelter v v' i j k h l n a b m) (he : n+a=1)
    (D : Shift S i j h k x ∨ Shift S i h j k x)
    (E : Shift S i j h l u ∨ Shift S i h j l u)
    (hx : x∈S.deck i 1) (hu : u∈S.deck i 1) :
    S.sl j x=S.sl j u ∧ S.sl h x=S.sl h u := by
  have w := Shift.strip (fun h=>Shift.short E (Wide.transfer U he h)) D
  have y := Shift.strip (fun h=>Shift.short D (Wide.backward U he h)) E
  rcases w with w|w <;> rcases y with y|y
  · exact w.same y hx hu
  · exact (w.different y).elim
  · exact (w.different y).elim
  exact (w.same y hx hu).symm

end Edge35

end Oda.Concrete.Smooth
