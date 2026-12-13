import L37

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

theorem Carpet.mask {u' v':ℤ} (A:S.Carpet i j u' v') (p:R4)
    (hi:S.pack p i=t+u') (hj:S.pack p j=s+v'):
    S.Mask i j t s (S.floors p):=by
  intro v h k M
  obtain ⟨x,xi,xj,xh,xk⟩:=M.site t s (S.floors p h) (S.floors p k)
  refine ⟨x,xi,xj,xh,xk,fun l _=>?_⟩
  have clip (l) (hl:S.sl l x=S.floors p l):
      ((0:ℤ):ℝ) ≤ S.val (p-embed x) l ∧ S.val (p-embed x) l ≤ ((1:ℤ):ℝ):=by
    rw [val_reflect,hl,Int.cast_zero,Int.cast_one]
    unfold floors;exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith only [Int.lt_floor_add_one (S.pack p l)]⟩
  have hit:=M.rectangle (p:=p-embed x) (t:=u') (s:=v')
    (by rw [val_reflect,hi,xi];ring) (by rw [val_reflect,hj,xj];ring)
    (clip h xh).1 (clip h xh).2 (clip k xk).1 (clip k xk).2 (A _ _ _ M)
  have :=(S.val_hull _).mp hit l
  rw [val_reflect] at this
  exact Int.le_floor.mpr (sub_nonneg.mp this)

omit [Fintype I] in
theorem floors_nonneg {p:R4} (h:0≤S.pack p i) : 0≤S.floors p i:=Int.floor_nonneg.mpr h

end Oda.Concrete.Smooth

