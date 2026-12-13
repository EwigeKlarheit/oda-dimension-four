import K4

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Triangle (S : Smooth V I) (v u w : V) (i j g h k : I) (n c d' : ℤ) : Prop where
  base : S.Board v i j h k
  east : S.Board u g j h k
  north : S.Board w i g h k
  on_i : S.level i u=n
  on_j : S.level j w=n
  plane (x : L4) : S.sl g x=n-S.sl i x-S.sl j x+c*S.sl h x+d'*S.sl k x

namespace Board
variable (M : S.Board v i j h k)
include M

theorem triangle_of_missing (hn : ¬ S.Pos i j h k 1 1 0 0) :
    ∃ (g : I) (c d' : ℤ) (u w : V), S.Triangle v u w i j g h k 1 c d' := by
  obtain ⟨w,g,n,c,d',hn',N,hj,hg,hl,he⟩ := M.incoming M.unit hn
  obtain ⟨u,m,l,hm,P,hi,_,_,hu⟩ := M.switch.next_j
  have h₁ : 0 ≤ S.sl g u.val := sub_nonneg.mpr (S.on_vertex g u)
  rw [he,show S.sl i u.val=m from hi,show S.sl j u.val=0 from P.i0,
    show S.sl h u.val=0 from P.h0,show S.sl k u.val=0 from P.k0] at h₁
  have h₂ : m=1 := by
    by_contra! h
    nlinarith [mul_pos (show 0<n by omega) (show 0<m-1 by omega)]
  subst h₂
  have h₃ : S.level g u=0 := by
    change S.sl g u.val=0
    rw [he,show S.sl i u.val=1 from hi,show S.sl j u.val=0 from P.i0,
      show S.sl h u.val=0 from P.h0,show S.sl k u.val=0 from P.k0];ring
  have hn₁ : S.row g v ≠ S.height g := fun e =>
    (show S.level g v ≠ 0 by omega) ((S.level_zero _ _).mpr e)
  have hrs := S.reverse_unit hu ((S.level_zero _ _).mp M.i0) ((S.level_zero _ _).mp h₃) hn₁
  have h₄ : n=1 := by unfold speed at hl;omega
  subst h₄
  have h₅ : g≠j := by rintro rfl;have := M.j0;omega
  refine ⟨g,c,d',u,w,M,⟨h₃,P.i0,P.h0,P.k0,h₅,N.jh,N.jk,P.ih,P.ik,M.hk⟩,N,hi,hj,?_⟩
  intro x;rw [he];ring

end Board

end Oda.Concrete.Smooth

