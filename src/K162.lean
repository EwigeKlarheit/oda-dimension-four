import K161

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
theorem rim_fence (hd:d'=1) {f:I} {e:ℤ}
    (plane:∀x:L4, S.sl f x=1-(1+c)*S.sl h x-S.sl k x+e*S.sl g x) :
    (∀r,S.brim g h r→ r=k ∨ r=i ∨ r=l ∨ r=f) ∧ 0≤H+b+(n+b)*e := by
  obtain ⟨u,N⟩:=R.top.north.swap.roll.rotate.rise_at_fence plane
  obtain ⟨y,M,_⟩:=R.roof
  obtain ⟨w,N'⟩:=M.swap.roll.rotate.rise_at_fence plane
  have Q:S.Quad y₁ u y w k i g h l f 1 H (n+b) :=
    ⟨R.top.north.swap.roll.rotate,N,M.swap.roll.rotate,N',by decide,
    fun x hg hh=>by rw [plane,hh,hg];ring,fun x hg hh=>by
      have ht:=R.top.plane x
      rw [hg,hh,hd] at ht
      rw [R.side,hh,show S.sl j x-1=S.sl k x by linarith];ring⟩
  obtain ⟨x,hx,hg,hi,hf,hh⟩:=N.diagonal.unit
  have hu:=(S.sl_iff _).mp hx l
  rw [plane,hg,hh] at hf
  have hk:S.sl k x=1+e := by linarith
  have ht:=R.top.plane x
  rw [hg,hh,hk,hd] at ht
  rw [R.side,hi,hh,hk,show S.sl j x-1=e by linarith] at hu
  exact ⟨fun _ he=> Q.brim he,by linarith⟩

theorem unjam (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') : False := by
  obtain ⟨hd,f,e,pl⟩:=R.fence hz J
  have he:=R.fence_cost hz J hd pl
  obtain ⟨sides,hu⟩:=R.rim_fence hd pl
  have hl:=R.low_end
  obtain ⟨_,hp,_⟩:=R.pressure hz J
  have hn : n+b≤0 := by omega
  have hA : 1≤H+n+2*b := by
    have := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤e-2 by omega)
    by_contra! hq
    have hn':n+b≤ -1:= by omega
    linarith
  obtain ⟨x,hi,hj,hh,hk⟩:=R.top.base.site 1 2 0 2
  have hg:S.sl g x=1 := by rw [R.top.plane,hh,hj,hk,hd];ring
  have hU:0≤S.sl l x := by rw [R.side,hi,hj,hh,hk];linarith
  have hF:0≤S.sl f x := by rw [pl,hg,hh,hk];linarith
  refine J.two ⟨x,base_low ⟨y₁,R.top.north.j0,R.top.north.h0⟩ hg hh ?_,hi,hj,hh,hk⟩
  intro r hr
  rcases sides r hr with e|e|e|e <;> subst r <;> omega
end Shelf

end Oda.Concrete.Smooth

