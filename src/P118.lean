import P117

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable (M : Rope (S.deck i t) H P Q w y) (T : S.Triad i H e r s P Q)
include M T

/-- The local determinant obstruction. A width-one edge is shared
by the two ambient charts. If both chosen steps are transfers, either
a rise along the edge excludes the opposite transfer by the unit-width
bound, or the two transfers have identical projected coordinates. -/
theorem no_rope (ht : t=0 ∨ t=1) : False := by
  obtain ⟨v,j,h,k,C⟩ := edge_chart M T ht
  obtain ⟨v',l,n,a,b,c,U,E,he⟩ := C.neighbor M ht
  obtain ⟨x,hx,h₀⟩ := M.low
  obtain ⟨y',hy',h₁⟩ := M.high
  obtain ⟨x,hx,hd,D⟩ := C.choose ht M.base.2 M.tip M.h hx h₀
  obtain ⟨u,hu,hp,G⟩ := E.choose (H:= -H) ht M.tip.2 M.base
    (by rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,M.h];omega) hy'
    (neg_lt_neg h₁)
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at hp
  rcases D with (⟨j',h'⟩|⟨j',h'⟩)|⟨eq,d⟩
  · exact C.first_axis M T hx hd hu hp j' h' G
  · exact C.swap.first_axis M T hx hd hu hp h' j' G.swap
  subst t
  rw [mul_one] at he
  rcases G with (⟨j',h'⟩|⟨j',h'⟩)|⟨_,g⟩
  · exact C.last_axis M T hx hd hu hp j' h' (.inr ⟨rfl,d⟩)
  · exact C.swap.last_axis M T hx hd hu hp h' j' (.inr ⟨rfl,d.symm⟩)
  obtain ⟨l,r⟩ := paired U he d g hx hu
  have p := C.project M P hx.2 M.p
  rw [l,r,←C.project M P hu.2 M.p] at p
  have q := (M.down _ hx hd).1
  have w := (M.up _ hu hp).1
  rw [M.p] at w
  omega

omit M T in
theorem no_zone (one : S.D z i=1) (U : S.Triad i H e r s P Q)
    (C : Rope (S.zoneSites z i β) H P Q w y) : False :=
  no_rope (C.back one) (Ridge38.axes_rev U β) (by cases β <;> simp)

end Edge35

end Oda.Concrete.Smooth
