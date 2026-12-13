import M140

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem up_bot (D:Double X n t) : Rise (S.deck i 0) (asTone n) (t:ℝ):=by
  obtain ⟨x,hx,hh⟩:=A.level_top R D false
  obtain ⟨y,hy,hg⟩:=A.level_bot R D false
  exact ⟨S.finite_deck i 0,⟨x,Zone.bot_equiv.mp hx,Int.cast_lt.mpr hh⟩,
    ⟨y,Zone.bot_equiv.mp hy,Int.cast_le.mpr hg⟩⟩

theorem up_top (D:Double X n t) :
    Rise (S.deck i 1) (asTone n) ((n z-t-1:ℤ):ℝ):=by
  obtain ⟨x,hx,hh⟩:=A.level_bot R D true
  obtain ⟨y,hy,hg⟩:=A.level_top R D true
  refine ⟨S.finite_deck i 1,⟨z-x,(Zone.top_equiv R.one).mp hx,?_⟩,
    ⟨z-y,(Zone.top_equiv R.one).mp hy,?_⟩⟩
  · rw[asTone_at,Int.cast_lt,map_sub];omega
  rw[asTone_at,Int.cast_le,map_sub];omega
end Team

def highBit (x:ℤ) : Bool := decide (0<x)

theorem highBit_pos (x:ℤ) : highBit x=true ↔ 0<x:=by simp[highBit]
theorem highBit_neg (x:ℤ) : highBit x=false ↔ x≤0:=by simp[highBit]
theorem highBit_reverse (x:ℤ) : highBit (1-x) = !highBit x:=by
  by_cases e:0<x
  · rw[(highBit_pos _).mpr e,(highBit_neg _).mpr (by omega)];rfl
  rw[(highBit_neg x).mpr (by omega),(highBit_pos _).mpr (by omega)];rfl

end Oda.Concrete.Smooth

