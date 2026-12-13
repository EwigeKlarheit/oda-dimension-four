import K158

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
theorem fence (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') :
    d'=1 ∧ ∃ (f:I) (e:ℤ), ∀x:L4,
      S.sl f x=1-(1+c)*S.sl h x-S.sl k x+e*S.sl g x := by
  have ha:0<H+n+b-1+a-b*c := by by_contra! he;exact R.even_fall hz J he
  obtain ⟨y,hy,hyi,hyj,hyh,hyk⟩:=J.focus
  rcases J.weak with hc|hc
  · have hd: d'=1 := (R.small_slope J).resolve_left (by omega)
    obtain ⟨x,hi,hj,hh,hk⟩:=R.top.base.site 1 2 1 2
    have hg : S.sl g x=0 := by rw [R.top.plane,hc,hd,hj,hh,hk];ring
    have hl : 0<S.sl l x := by rw [R.side,hi,hj,hh,hk];rw [hc] at ha;linarith
    have no:¬Site V 1 x:=fun hx=>J.one2 hc hd ⟨x,hx,hi,hj,hh,hk⟩
    have sides:∀ f, S.adjacent k f → 0≤S.sl f x ∧ (S.sl f x=0→f=g) := by
      intro f hf
      rcases (R.wedge hc).rims hf with e|e|e|he
      · subst f;omega
      · subst f;omega
      · subst f;exact ⟨hg.ge,fun _=>rfl⟩
      rcases R.rim he with e|e|e|e <;> subst f <;> first | exact ⟨hg.ge,fun _=>rfl⟩ | omega
    obtain ⟨d,di,dj,dh,dk⟩:=R.top.base.site 0 0 2 1
    have dg:S.sl g d=0 := by rw [R.top.plane,hc,hd,dj,dh,dk];ring
    have dl:0≤S.sl l d := by
      have h₁:=(R.triangle_peak hc).2;rw [hd] at h₁;rw [R.side,di,dj,dh,dk];linarith
    have dx:=R.low_slope hc dk di.ge dj.ge (by omega) dg.ge dl
    have hyg:S.sl g y=0 := by rw [R.top.plane,hc,hd,hyj,hyh,hyk];ring
    obtain ⟨u,f,e,_,W,_⟩:= R.top.north.swap.diagonal.swap.stop_high hz.high
      hk sides no dx dk dg (show 0<S.sl h d by omega) hy hyk hyg (by omega)
    exact ⟨hd,f,e,fun x=>by rw [W.plane,hc];ring⟩
  have hd:=J.steep
  obtain ⟨x,hi,hj,hh,hk⟩:=R.top.base.site 1 2 1 1
  have hg : S.sl g x=d'-1 := by rw [R.top.plane,hc,hj,hh,hk];ring
  have hl : 0<S.sl l x := by rw [R.side,hi,hj,hh,hk];rw [hc] at ha;linarith
  have no:¬Site V 1 x:=fun hx=>J.one (by omega) ⟨x,hx,hi,hj,hh,hk⟩
  have hd' : d'=1 := by
    by_contra! h'
    apply no (R.top.base.roll.pair_strict hz.high hh hk ?_)
    intro f hf
    rcases R.rim hf with e|e|e|e <;> subst f <;> omega
  have hyg:S.sl g y=0 := by rw [R.top.plane,hc,hd',hyj,hyh,hyk];ring
  have sides:∀ f, S.brim h k f → 0≤S.sl f x ∧ (S.sl f x=0→f=g) := by
    intro f hf
    rcases R.rim hf with e|e|e|e
    · subst f;omega
    · subst f;omega
    · subst f;exact ⟨by omega,fun _=>rfl⟩
    · subst f;omega
  obtain ⟨f,e,u,w,T,_⟩:=R.top.north.roll.swap.stop_pair hz.high hh hk sides no hy
    (by omega) hyg (by omega)
  exact ⟨hd',f,e,fun x=>by rw [T.plane,hc];ring⟩
end Shelf

end Oda.Concrete.Smooth

