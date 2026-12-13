import L21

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

namespace Outside
variable (R:S.Outside z i)
include R

theorem roof (ht:¬S.Tall i) : ∃g:I,S.Upside i g :=by
  obtain ⟨v,hv⟩:=S.touches i
  obtain ⟨j,h,k,M⟩:=single_board ((S.level_zero _ _).mpr hv)
  obtain ⟨g,A,_⟩:=M.one_lid R ht
  exact ⟨g,A⟩

theorem high_flank (ht:S.Tall i) (H:S.Flank i j) :
    ∃ x,Site V 1 x ∧ S.sl i x=1 ∧ 3≤S.sl j x :=by
  obtain ⟨v,w,E⟩:=S.extremes i (S.row j)
  obtain ⟨x,y,hx,hy,_,hy',he⟩:=E.width_actual R H.active ht
  have hh:=(S.sl_iff x).mp hx j
  exact ⟨y,hy,hy',by unfold sl at hh ⊢;omega⟩

omit [Fintype I] in
theorem flipped (A:S.Upside i g) : S.Outside z g :=by
  have he:=A (z-0)
  simp only [sl_sub,R.one] at he
  exact ⟨R.nonneg,by have := A 0;omega,R.miss⟩

end Outside

namespace Upside
variable (A:S.Upside i g)
include A

omit [Fintype I] in
theorem flip : S.Upside g i:=fun x=>by rw [A];ring

omit [Fintype I] in
theorem distinct : i≠g:=by
  rintro rfl;have := A 0;omega

theorem transfer (H:S.Flank i j) : S.Flank g j :=by
  obtain ⟨hn,v,hi,hj⟩:=H
  obtain ⟨h,k,M⟩:=board_of hn hi hj
  have hv:S.level g v=1:=by
    change S.sl g v=1;rw [A,show S.sl i v=0 from hi];ring
  obtain ⟨w,N,_⟩:=M.adjacent hv (by rw [A,S.first_main hi];ring)
  exact N.flank

end Upside

end Oda.Concrete.Smooth

