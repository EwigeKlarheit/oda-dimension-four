import L59

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i k g h j 1 c d')
include T

theorem segment_covered {p:R4} (R:S.Outside z i) (ht:S.Tall i)
    (H:S.InnerRim i j p) (hc:c=0) :
    ∃ x∈S.plank i j 0 0,p-embed x∈hull V:=by
  obtain ⟨hh,hk,hg,he⟩:=T.bundle H
  rw [hc,Int.cast_zero,zero_mul] at he
  have hd':S.pack p k ≤ d':=by linarith
  have hd:0≤d':=by exact_mod_cast (show (0:ℝ)≤d' by linarith only [hk,hd'])
  obtain ⟨w,l,n,a,b,e,U⟩:=T.frame.shelter
  obtain ⟨X,Y⟩:=T.ridge_ends hd hc U
  have hb:=X.nn.2.2.1
  have hb':=Y.nn.2.2.1
  have topr:S.Pos i j h k 0 0 (n+e) 1:=by
    simpa using U.upper U.top.roll.switch.unit.switch.roll_back
  have q:=U.sum p
  rw [H.sum,H.tight] at q
  obtain ⟨ε,hε,m,hm,hm',hr,hu⟩:=fit_slope (show 0≤n by have:=U.width;omega)
    topr.nn.2.2.1 hb hb' (U.margin R ht hb) (by linarith only [hh]:0≤S.pack p h) hk hd'
    (by push_cast;linarith only [q,H.inside _ U.top.rotate.flank])
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hε
  have hx:S.Pos i j h k 0 0 0 ε:=by
    rcases hε with rfl|rfl
    · exact U.base.at_corner
    exact U.base.roll.switch.unit.switch.roll_back
  have hx':S.Pos i j h k 0 0 (n+e*ε) ε:=by
    rcases hε with rfl|rfl
    · simpa using U.upper U.top.at_corner
    simpa using topr
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=U.base.along_h hx hx' hm hm'
  refine ⟨x,⟨hx,xi,xj⟩,?_⟩
  apply T.frame.swap.real_strip (t:=1) (s:=1) (a:=0) (b:=d') (m:=n+a+b) (n:=e)
  · rw [val_reflect,xi,H.sum];simp
  · rw [val_reflect,xj,H.tight];simp
  · rw [val_reflect,xk];rcases hε with rfl|rfl <;>push_cast <;>linarith only [hk]
  · rw [val_reflect,xk];rcases hε with rfl|rfl <;>push_cast <;>linarith only [hd']
  · rw [val_reflect,xh];exact sub_nonneg.mpr hr
  · rw [val_reflect,val_reflect,xk,xh];linarith only [hu]
  · exact (T.bridge hd).swap
  · simpa using X.swap
  · exact (T.across hd).swap
  exact Y.swap

end Triangle

end Oda.Concrete.Smooth

