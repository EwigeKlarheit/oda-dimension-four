import P158

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge36
open Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable (M : Rope (S.deck i t) H P Q w y) (T : S.Triad i H e r s P Q)
include M T

/-- The weak-sign variant used in Case I: the like-sign coordinate
of the two selected projections has unit magnitude at both ends. -/
theorem units (ht : t=0 ∨ t=1) :
    (∃x∈S.deck i t,H x<H w ∧ Q x-Q w= -1) ∧
    (∃u∈S.deck i t,H y<H u ∧ Q u-Q y= -1) := by
  obtain ⟨v,j,h,k,C⟩ := edge_chart M T ht
  obtain ⟨v',l,n,a,b,c,U,E,he⟩ := C.neighbor M.thick ht
  obtain ⟨x,hx,h₀⟩ := M.low
  obtain ⟨y',hy',h₁⟩ := M.high
  obtain ⟨x,hx,hd,D⟩ := C.choose ht M.base.2 M.tip M.h hx h₀
  obtain ⟨u,hu,hp,G⟩ := E.choose (H:= -H) ht M.tip.2 M.base
    (by rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,M.h];omega) hy'
    (neg_lt_neg h₁)
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at hp
  rw [M.q]
  refine (fun h : Q x-Q w= -1 ∧ Q u-Q w= -1 => ⟨⟨x,hx,hd,h.1⟩,u,hu,hp,h.2⟩) ?_
  rcases D with (⟨j',h'⟩|⟨j',h'⟩)|⟨eq,d⟩
  · exact first_axis C M T hx hd hu hp j' h' G
  · exact first_axis C.swap M T hx hd hu hp h' j' G.swap
  subst t
  rw [mul_one] at he
  rcases G with (⟨j',h'⟩|⟨j',h'⟩)|⟨_,g⟩
  · exact last_axis C M T hx hd hu hp j' h' (.inr ⟨rfl,d⟩)
  · exact last_axis C.swap M T hx hd hu hp h' j' (.inr ⟨rfl,d.symm⟩)
  obtain ⟨l,r⟩ := Edge35.paired U he d g hx hu
  have p := C.project M.thick P hx.2 M.p
  rw [l,r,←C.project M.thick P hu.2 M.p] at p
  have q := (M.down _ hx hd).1
  have w := (M.up _ hu hp).1
  rw [M.p] at w
  omega


omit M T in
theorem zone_units (one : S.D z i=1) (U : S.Triad i H e r s P Q)
    (C : Rope (S.zoneSites z i β) H P Q w y) :
    (∃x, S.LowSite z i β x ∧ H x<H w ∧ Q x-Q w= -1) ∧
    (∃u, S.LowSite z i β u ∧ H y<H u ∧ Q u-Q y= -1) := by
  obtain ⟨⟨x,hx,hd,hq⟩,⟨u,hu,hp,hr⟩⟩ := units (C.back one)
    (Ridge38.axes_rev U β) (by cases β <;> simp)
  have e := LowChart.back_diff z β H x w
  have f := LowChart.back_diff z β H u y
  exact ⟨⟨_,(LowChart.layer_zone one _ _).mp hx,by omega,
      by have := LowChart.back_diff z β Q x w;omega⟩,
    _,(LowChart.layer_zone one _ _).mp hu,by omega,
      by have := LowChart.back_diff z β Q u y;omega⟩

end Edge36

end Oda.Concrete.Smooth
