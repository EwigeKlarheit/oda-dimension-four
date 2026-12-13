import K157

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
theorem low_slope (hc:c= -1) (hk:S.sl k x=1)
    (hi:0≤S.sl i x) (hj:0≤S.sl j x) (hh:0≤S.sl h x) (hg:0≤S.sl g x)
    (hl:0≤S.sl l x) : Site V 1 x := by
  apply low_criterion hk
  intro f hf
  rcases (R.wedge hc).rims hf with rfl|rfl|rfl|he <;> try omega
  rcases R.rim he with rfl|rfl|rfl|rfl <;> omega

theorem even_fall (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') (ha:H+n+b-1+a-b*c≤0) :
    False := by
  obtain ⟨hH,hn,ha,hb,hd⟩:=R.even hz J ha
  obtain ⟨u,M,_⟩:=R.roof
  rcases J.weak with hc|hc
  · have hn' : ¬S.climb k (fun e=>e=g ∨ e=l) := by
      intro hr
      obtain ⟨x,hi,hj,hh,hk⟩:=R.top.base.site 1 2 1 2
      have hl:S.sl l x=0 := by rw [R.side,hn,ha,hb,hi,hj];ring
      have hg:S.sl g x=0 := by rw [R.top.plane,hd,hc,hh,hk,hj];ring
      refine J.one2 hc hd ⟨x,base_high (R:=fun e=>e=g) ⟨u,M.k0,M.i0⟩ hk hl ?_ ?_,hi,hj,hh,hk⟩
      · intro f hf
        obtain ⟨hn₁,hn₂,v,hv,hu,hf⟩:=hf
        rcases (R.wedge hc).rims (l:=f) ⟨⟨v,hv,hf⟩,hn₁⟩ with e|e|e|he
        · subst f;omega
        · subst f;omega
        · subst f;exact ⟨hg.ge,fun _=>rfl⟩
        rcases R.rim he with e|e|e|e
        · subst f;omega
        · subst f;omega
        · subst f;exact ⟨hg.ge,fun _=>rfl⟩
        · contradiction
      obtain ⟨d,h₀,h₁,h₂⟩:=hr
      exact ⟨d,h₀,h₁,fun f hf=>h₂ f hf.symm⟩
    obtain ⟨x,hi,hj,hh,hk⟩:=R.top.base.site H 1 1 1
    have hl:S.sl l x=0 := by rw [R.side,hn,ha,hb,hi,hj];ring
    have hg:S.sl g x=0 := by rw [R.top.plane,hd,hc,hh,hk,hj];ring
    have hx := R.low_slope hc hk (by omega) (by omega) (by omega) hg.ge hl.ge
    obtain ⟨y,f,e,r,Y,hy⟩:=M.swap.roll.swap.capped_pair hn' hx hk (show 0<S.sl h x by omega) hg hl
    exact R.at_x (e:=e) (r:=r) J hd hH hn ha hb Y.rotate.swap (fun x=>by rw [hy,hc];ring)
  have no : ¬ S.Pos h k g l 1 1 0 0 := by
    rintro ⟨x,hx,hh,hk,hg,hl⟩
    rw [R.top.plane,hc,hd,hk] at hg
    have hj : S.sl j x=2 := by linarith
    rw [R.side,hn,ha,hb,hj] at hl
    exact J.one (by omega) ⟨x,hx,by linarith,hj,hh,hk⟩
  obtain ⟨f,e,r,u,y,T⟩:=M.roll.swap.triangle_of_missing no
  exact R.at_x (e:=e) (r:=r) J hd hH hn ha hb T.north.diagonal.switch (fun x=>by rw [T.plane,hc];ring)
end Shelf

end Oda.Concrete.Smooth

