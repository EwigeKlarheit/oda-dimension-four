import L46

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
variable (T:S.Triangle v y₁ y₂ h k g i j 1 c d')
include T

theorem collect {p:R4} (hi:S.pack p i=1) (hj:0≤S.pack p j) (hj':S.pack p j≤1)
    (h₁:0≤S.pack p h) (h₂:0≤S.pack p k) (h₃:0≤S.pack p g)
    (hr:1+c ≤ S.floors p h+S.floors p k+S.floors p g) :
    ∃x∈S.plank i j 1 0,p-embed x∈hull V :=by
  let a:=min (1+c) (S.floors p h)
  let b:=min (1+c-a) (S.floors p k)
  have hg:=T.gain
  have f₁:=floors_nonneg h₁
  have f₂:=floors_nonneg h₂
  have f₃:=floors_nonneg h₃
  have ha:0≤a:=le_min (by omega) f₁
  have ha':a≤1+c:=min_le_left _ _
  have hb:0≤b:=le_min (by omega) f₂
  have hb':b≤1+c-a:=min_le_left _ _
  have hu:(a:ℝ)≤S.pack p h:=Int.le_floor.mp (min_le_right _ _)
  have hv:(b:ℝ)≤S.pack p k:=Int.le_floor.mp (min_le_right _ _)
  have hw:((1+c-a-b:ℤ):ℝ)≤S.pack p g:=by
    apply Int.le_floor.mp
    unfold b a floors at *
    omega
  obtain ⟨x,hx,xh,xk,xi,xj⟩:=T.one_cost ha hb (by omega)
  refine ⟨x,⟨hx,xi,xj⟩,T.low_band ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [val_reflect,hi,xi,Int.cast_one,sub_self]
  · rw [val_reflect,xj,Int.cast_zero,sub_zero];exact hj
  · rw [val_reflect,xj,Int.cast_zero,sub_zero];exact hj'
  · rw [val_reflect,xh];exact sub_nonneg.mpr hu
  · rw [val_reflect,xk];exact sub_nonneg.mpr hv
  have he:=T.packed p
  rw [hi] at he
  rw [val_reflect,val_reflect,val_reflect,xh,xk,xj,Int.cast_zero,sub_zero]
  push_cast at hw
  linarith only [he,hw]

end Triangle

end Oda.Concrete.Smooth

