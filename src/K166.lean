import K165

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k n c d')
include T
theorem first_at_two (W:S.Lid h k l r) (hr:1≤r)
    (hn:n≤2) (hc:3≤n+c) (he:3≤n+c+d') :
    S.Pos i j h k 1 2 2 1 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=T.base.site 1 2 2 1
  have hT:0<S.sl g x := by rw [T.plane,hi,hj,hh,hk,mul_one];omega
  have hL:0≤S.sl l x := by rw [W.plane,hh,hk,mul_one];omega
  refine ⟨x,W.low hk (by omega) hL ?_,hi,hj,hh,hk⟩
  intro f hf;rcases T.brim hf with e|e|e <;> subst f <;> omega

theorem second_at_two (hz:S.Near z i j) (W:S.Lid h k l r) (hr:1≤r)
    (hn:n≤2) (he:3≤n+c+d') : S.Pos i j h k 1 2 2 2 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=T.base.site 1 2 2 2
  have hT:0<S.sl g x := by rw [T.plane,hi,hj,hh,hk];omega
  have hL:0<S.sl l x := by rw [W.plane,hh,hk];omega
  refine ⟨x,W.high hk (by omega) hL.le (by omega) (by omega) ?_ (S.reach hz.high _),hi,hj,hh,hk⟩
  intro f hf;rcases T.brim hf with e|e|e <;> subst f <;> omega

theorem unit_ray (hz:S.Near z i j) (hn:n≤2) (C:S.PairedList i j h k)
    (A:S.Tight z i j h m x) (hh:S.sl h x=1) (hk:S.sl k x=0) : S.Stroll i j h k x := by
  obtain ⟨hm,P⟩:=A.matched T.base C
  have hq:=T.bound P;rw [hh,hk,zero_add,mul_one,mul_one] at hq
  have hp:=T.bound (pos_of_plank h k A.real);rw [hh,hk,mul_one,mul_zero] at hp
  by_cases hr:S.climb h (fun f=>f=k)
  · exact A.flat_step hk (by rw [hh];exact T.p_second hn (by omega) hr)
  obtain ⟨l,e,W⟩:=T.p_lid (by omega) hr
  have he:=W.positive hz.high
  exact False.elim (A.excl (T.first_at_two W he hn (by omega) (by omega))
    (T.second_at_two hz W he hn (by omega)) (by have := hz.high h;omega) (by decide))
end Triangle

end Oda.Concrete.Smooth

