import K151

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf
variable {H:ℤ} (R:S.Shelf v y₁ w i j h k g l H n a b c d')
include R
theorem low_end : 1≤H-n := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=R.top.base.unit
  have := (S.sl_iff _).mp hx l
  rw [R.side,hi,hj,hh,hk] at this;linarith

theorem pressure (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') :
    1≤H+n+b ∧ H+n+2*b≤1 ∧ b≤0 := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=J.focus
  have hU := (S.sl_iff _).mp hx l
  rw [R.side,hi,hj,hh,hk] at hU
  have ha : 1≤H+n+b := by linarith
  suffices hb : H+n+2*b≤1 by omega
  by_contra! hb
  obtain ⟨y,hi,hj,hh,hk⟩:=R.top.base.site 1 2 0 2
  obtain ⟨u,hu,he,hu'⟩ := R.rising hz J
  have hl : 0<S.sl l y := by rw [R.side,hi,hj,hh,hk];linarith
  have hg : 0<S.sl g y := by rw [R.top.plane,hj,hh,hk];linarith [J.steep]
  refine J.two ⟨y,R.top.base.swap.roll.high_strict hk hh ?_ hu he (hu' h rfl),hi,hj,hh,hk⟩
  intro f hf
  rcases R.rim hf.swap with rfl|rfl|rfl|rfl <;> omega

omit [Fintype I] in
theorem wedge (hc:c= -1) : S.Spring j h g k d' := by
  have hgj:g≠j:=by
    intro he
    have M:=R.top.base
    have hp:=R.top.plane v.val
    rw [he,show S.sl j v.val=0 from M.j0,show S.sl h v.val=0 from M.h0,
      show S.sl k v.val=0 from M.k0,mul_zero,mul_zero] at hp;omega
  exact ⟨R.top.north.jk,hgj,R.top.north.jh,fun x=>by rw [R.top.plane,hc];ring⟩
end Shelf

end Oda.Concrete.Smooth

