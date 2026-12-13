import L50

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

theorem Outside.forward (R:S.Outside z i): S.Prescribe z i 1:=by
  intro d hd hi
  obtain ⟨u,hu,j,H,hj⟩:=R.outer d hd hi
  have cover : ∃t:ℝ,0≤t ∧ ∃x∈S.plank i j 1 0,embed z+t • d-embed x∈hull V:=by
    by_cases good:S.Carpet i j 0 0
    · exact ⟨u,hu.le,H.cover good⟩
    obtain ⟨_,_,_,_,_,_,_,_,T⟩:=no_carpet good
    exact T.outer_choice hu.le hi hj R H
  obtain ⟨t,ht,x,hx,hp⟩:=cover
  exact ⟨t,ht,x,hx.1,hx.2.1,hp⟩

theorem Outside.reverse_short (R:S.Outside z i) (ht:¬S.Tall i) : S.Prescribe z i 0:=by
  obtain ⟨g,A⟩:=R.roof ht
  simpa only [sub_self] using A.alternate (R.flipped A).forward

end Oda.Concrete.Smooth

