import P141

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
namespace Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b c d t' : ℤ} {n n' : L4 →+ ℤ}
  {R : Pane X n t} {U : Pane X n' t'}

def Positive (B : α → Bool) (X : α → L4) (n n' : L4 →+ ℤ) (t t' : ℤ) :=
  ∃R : Pane X n t, ∃U : Pane X n' t', ∃a b c d, marked B R ∧ Base R U a b c d ∧ Basis a b c d

namespace Base
variable (D : Base R U a b c d) (M : marked B R)
include D M

theorem positive_four (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) :
    Positive B X n n' t t' := by
  rcases D.det with g|g
  · exact ⟨R,U,_,_,_,_,M,D,ha,hb,hc,hd,g⟩
  exact ⟨R,U.swap,_,_,_,_,M,D.swap,hc,hd,ha,hb,
    by rw [mul_comm c,mul_comm d];omega⟩

theorem positive_two (ha : 1≤a) (hb : b≠0) (hc : 1≤c) (hd : d≠0) :
    Positive B X n n' t t' := by
  have e := D.det
  rcases lt_or_ge b 0 with lt|gt
  · have neg : d<0 := by
      by_contra! bad
      have u := le_mul_of_one_le_left bad ha
      have v := mul_le_mul_of_nonpos_left hc lt.le
      rw [mul_one] at v;omega
    exact D.reversed.positive_four M.across ha (by omega) hc (by omega)
  have pos : 1≤d := by
    by_contra! bad
    have u := mul_le_mul_of_nonpos_right ha (show d≤0 by omega)
    have v := le_mul_of_one_le_right gt hc
    rw [one_mul] at u;omega
  exact D.positive_four M ha (by omega) hc pos

theorem positive (h : separate R U) : Positive B X n n' t t' := by
  obtain ⟨ha,hb,hc,hd⟩ := D.entries h
  rcases lt_or_ge a 0 with lt|gt <;> rcases lt_or_ge c 0 with lt'|gt'
  · exact D.first.second.positive_two M (by omega) (by omega) (by omega) (by omega)
  · exact D.first.positive_two M (by omega) (by omega) (by omega) hd
  · exact D.second.positive_two M (by omega) hb (by omega) (by omega)
  exact D.positive_two M (by omega) hb (by omega) hd

end Base

end Normalize
end LastForty

end Oda.Concrete.Smooth
