import K182

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r 1 (-1) c d')
include B
theorem corner_chord {f:I} (hz:S.Near z i j) (hc:r<c)
    (W:S.Lid h k f n) (hn:2≤n) : S.Pos i j h k 2 1 3 2 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 2 1 3 2
  have hd:=B.minus_bound rfl
  have hu:S.sl l x=0 := by rw [B.side,hi,hh,hk];ring
  have hg:0<S.sl g x := by
    rw [B.high,hi,hj,hh,hk,show (1:ℤ)-2= -1 by decide,mul_neg_one];omega
  have hf:0<S.sl f x := by rw [W.plane,hh,hk];omega
  refine ⟨x,?_,hi,hj,hh,hk⟩
  by_contra H
  have sides:∀ e,S.adjacent k e → 0≤S.sl e x ∧ (S.sl e x=0 → e=l) := by
    intro e he
    rcases W.sides he with rfl|rfl|ht <;> try omega
    rcases B.brim ht with rfl|rfl|rfl|rfl <;> try omega
    exact ⟨hu.ge,fun _=>rfl⟩
  obtain ⟨u,N,_⟩:=B.bottom
  obtain ⟨y,hy,yi,yj,yh,yk⟩:=B.y_first (t:=3) (s:=1) (m:=3) W (by decide) le_rfl
    (by decide) (by omega) (by decide) (by rw [show (1:ℤ)-3= -2 by decide];omega)
  have yl:S.sl l y=0 := by rw [B.side,yi,yh,yk];ring
  obtain ⟨_,_,e,_,R,he⟩:=N.switch.swap.diagonal.stop_high hz.high hk sides H
    hy yk yl (by omega) hy yk yl (by omega)
  obtain ⟨d,hd,dk,dl,dj,dh⟩:=R.jump N.switch.swap.diagonal
  have := (S.sl_iff d).mp hd i
  rw [B.side,dh,dk] at dl
  omega

theorem neg_y {f:I} (hz:S.Near z i j) (F:S.Final i j) (hr:1≤r)
    (A:S.Tight z j i h m x) (W:S.Lid h k f n) : False := by
  have hc:r<c := by by_contra! h';exact B.no_triple F h'
  have hd:=(B.depth hz).1
  have he:=B.minus_bound rfl
  have hn:2≤n := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (show n≤1 by omega) (show 0≤S.D z k by have := hz.high k;omega)
    have := W.cost hz.high;omega
  have h₁ := A.low_y (B.unit_x (by decide) (by omega)).switch
  exact A.excl (B.y_first (t:=2) (s:=1) (m:=3) W (by decide) le_rfl
      (by decide) (by omega) (by decide) (by rw [show (1:ℤ)-2= -1 by decide,mul_neg_one];omega)).switch
      (B.corner_chord hz hc W hn).switch (by have := hz.high k;omega) (by decide)
end Bend

end Oda.Concrete.Smooth

